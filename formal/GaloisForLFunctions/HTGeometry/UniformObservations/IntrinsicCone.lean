import GaloisForLFunctions.HTGeometry.UniformObservations.ScalarForm
import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnSegre

/-!
# The maximum cone without a prescribed metric

The scalar determines a symmetric form at each input. The vanishing
of its two by two minors recognizes the maximum cone, using no metric.
The diagonal entries alone would allow independent sign choices.
A nonzero entry on a compatible pair has a nonzero common blocker.
The minor through that blocker fixes the sign.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

open Activation Reality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The form at z has rank at most one. This definition includes zero. -/
def Pure (R : V → ℂ) (z : V) : Prop :=
  ∀ a b c d, form R z a b * form R z c d = form R z a d * form R z c b

variable {E : Type*} [Fintype E] {N : Set (Set E)} {z : E → ℂ}

def overlap (z w : E → ℂ) := ∑ x, z x * conj (w x)

theorem overlap_self (z : E → ℂ) : overlap z z = (mass z : ℂ) := by
  simp only [overlap,mass,mul_conj,Complex.ofReal_sum]

theorem overlap_probe (z : E → ℂ) (x : E) : overlap z (indicator {x}) = z x := by
  simp only [overlap,indicator,Set.mem_singleton_iff,apply_ite (conj : ℂ → ℂ),
    map_one,map_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem on_probe (p : Pairs N) (z : E → ℂ) (x y : E) :
    form (returned N) z (indicator {x}) (indicator {y}) = signal N z x y := by
  rw [form_eq p,evaluate,Fintype.sum_prod_type]
  simp only [indicator,Set.mem_singleton_iff,apply_ite (conj : ℂ → ℂ),
    map_one,map_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem fixed_form (p : Pairs N) (h : Fixed N z) (u v : E → ℂ) :
    form (returned N) z u v = overlap z u * overlap z v := by
  rw [form_eq p,evaluate,Fintype.sum_prod_type,overlap,overlap,sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [h,map_mul,mul_mul_mul_comm]

theorem fixed_of_pure (p : Pairs N) (h : Pure (returned N) z) : Fixed N z := by
  have minor (x y a b : E) :
      signal N z x y * signal N z a b = signal N z x b * signal N z a y := by
    simpa only [on_probe p] using h (indicator {x}) (indicator {y}) (indicator {a}) (indicator {b})
  have at_edge {x y} (t : Touch N x y) : signal N z x y = z x * z y := by
    rw [signal,Matrix.of_apply,if_pos t]
  have diag (x : E) : signal N z x x = z x * z x := at_edge (.inl rfl)
  intro x y
  by_cases t : Touch N x y
  · exact at_edge t
  by_cases e : signal N z x y = 0
  · have v := minor x x y y
    rw [e,zero_mul,diag,diag,mul_mul_mul_comm,mul_self_eq_zero] at v
    exact e.trans v.symm
  obtain ⟨a,b,q⟩ := p.partner t
  have nz : z a ≠ 0 := by
    rw [(p.reciprocal t q).signal_eq q.1] at e
    exact left_ne_zero_of_mul e
  have v := minor x y a a
  rw [diag,at_edge q.left.1.flip,at_edge q.right.1,mul_comm (z a) (z y),
    mul_mul_mul_comm (z x)] at v
  exact mul_right_cancel₀ (mul_ne_zero nz nz) v

theorem pure_fixed (p : Pairs N) : Pure (returned N) z ↔ Fixed N z := by
  refine ⟨fixed_of_pure p,fun f a b c d => ?_⟩
  simp only [fixed_form p f]
  ac_rfl

theorem pure_iff (h : RealReturn N) (z : E → ℂ) : Pure (returned N) z ↔ Peak N z :=
  (pure_fixed h.tests.pairs).trans (h.tests.pairs.lossless.maximal_iff z).symm

/-- Pure rays and all their incidences are determined before choosing
an orientation, an orthonormal basis or a Hilbert space norm. -/
theorem pure_tensor {m : E → E → E} (h : Binary.Responds N m) (z : E → ℂ) :
    Pure (returned N) z ↔ ∃ u v,
      h.matrix z = GaloisForLFunctions.HTGeometry.criticalHorizonSegreTensor u v :=
  (pure_iff ((reality_iff N).mpr h.pairs) _).trans (h.peak_iff _)

#print axioms on_probe
#print axioms fixed_form
#print axioms pure_fixed
#print axioms pure_iff
#print axioms pure_tensor

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
