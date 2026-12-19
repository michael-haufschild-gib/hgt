import GaloisForLFunctions.HTGeometry.UniformObservations.IntrinsicCone
import GaloisForLFunctions.HTGeometry.UniformObservations.PeakIncidence

/-!
# The scalar fixes the metric and the vector return

On each pure line the scalar gives the magnitude, and the associated
form gives all pairings with the line. These prescriptions have a unique
extension additive in the first slot. This extension is the ordinary
complex inner product, linear in its first input. It turns the scalar
form into a unique vector echo on every input.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

open Activation Reality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- No definiteness, symmetry, continuity or scalar compatibility is
required of H. All tests refer to the scalar and vector operations. -/
def FitsMetric (R : V → ℂ) (H : V → V → ℂ) : Prop :=
  (∀ x y w, H (x+y) w = H x w + H y w) ∧
    ∀ z, Pure R z → ∀ w, (Real.sqrt (R z).re : ℂ) * H z w = form R z z w

def FitsEcho (R : V → ℂ) (H : V → V → ℂ) (D : V → V) : Prop :=
  ∀ z w, H (D z) w = form R z z w

variable {E : Type*} [Fintype E] {N : Set (Set E)} {H : (E → ℂ) → (E → ℂ) → ℂ}

theorem mass_nonnegative (z : E → ℂ) : 0 ≤ mass z :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem mass_zero (z : E → ℂ) : mass z = 0 ↔ z = 0 := by
  rw [mass,sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)]
  simp only [normSq_eq_zero,mem_univ,forall_const,funext_iff,Pi.zero_apply]

theorem overlap_add (x y w : E → ℂ) : overlap (x+y) w = overlap x w + overlap y w := by
  simp only [overlap,Pi.add_apply,add_mul,sum_add_distrib]

theorem overlap_fits (h : RealReturn N) : FitsMetric (returned N) overlap := by
  refine ⟨overlap_add,fun z p w => ?_⟩
  have e : (returned N z).re = (mass z)^2 := (pure_iff h z).mp p
  have g := h.tests.pairs
  rw [fixed_form g ((pure_fixed g).mp p),overlap_self,e,Real.sqrt_sq (mass_nonnegative z)]

theorem metric_zero (f : FitsMetric (returned N) H) (w : E → ℂ) : H 0 w = overlap 0 w := by
  have u := f.1 0 0 w
  rw [add_zero] at u
  have eq : H 0 w = 0 := add_left_cancel (u.symm.trans (add_zero _).symm)
  simpa only [overlap,Pi.zero_apply,zero_mul,sum_const_zero] using eq

theorem at_pure (h : RealReturn N) (f : FitsMetric (returned N) H)
    {z : E → ℂ} (p : Pure (returned N) z) (w : E → ℂ) : H z w = overlap z w := by
  by_cases e : z = 0
  · subst z
    exact metric_zero f w
  have g : (returned N z).re = (mass z)^2 := (pure_iff h z).mp p
  have n : (Real.sqrt (returned N z).re : ℂ) ≠ 0 := by
    rw [g,Real.sqrt_sq (mass_nonnegative z),ofReal_ne_zero]
    exact mt (mass_zero z).mp e
  exact mul_left_cancel₀ n ((f.2 z p w).trans ((overlap_fits h).2 z p w).symm)

theorem probe_sum (z : E → ℂ) : ∑ x : E, z x • indicator {x} = z := by
  funext t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,indicator,Set.mem_singleton_iff,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

theorem metric_iff (h : RealReturn N) :
    FitsMetric (returned N) H ↔ H = overlap := by
  refine ⟨fun f => ?_,by rintro rfl; exact overlap_fits h⟩
  funext z w
  rw [← probe_sum z]
  apply sum_induction (fun x => z x • indicator {x}) (fun y => H y w = overlap y w)
  · intro i j ei ej
    rw [f.1,overlap_add,ei,ej]
  · exact metric_zero f w
  intro x _
  exact at_pure h f ((pure_iff h _).mpr (Projective.single_peak h.tests.pairs x (z x))) w

theorem echo_form (p : Pairs N) : FitsEcho (returned N) overlap (echo N) := by
  intro z w
  rw [form_eq p,evaluate_swap p z w z,evaluate,Fintype.sum_prod_type,overlap]
  refine sum_congr rfl fun x _ => ?_
  rw [signal_echo,Finset.sum_mul]
  exact sum_congr rfl fun y _ => by rw [map_mul,mul_assoc,mul_comm (conj (z y))]

theorem echo_iff (h : RealReturn N) (f : FitsMetric (returned N) H) {D : (E → ℂ) → E → ℂ} :
    FitsEcho (returned N) H D ↔ D = echo N := by
  rw [(metric_iff h).mp f]
  have q := echo_form h.tests.pairs
  refine ⟨fun g => ?_,by rintro rfl; exact q⟩
  funext z x
  rw [← overlap_probe (D z) x,← overlap_probe (echo N z) x,g z,q z]

theorem recover (h : RealReturn N) :
    ∃! H, FitsMetric (returned N) H ∧ ∃! D, FitsEcho (returned N) H D := by
  have g := overlap_fits h
  exact ⟨overlap,⟨g,echo N,echo_form h.tests.pairs,fun _ => (echo_iff h g).mp⟩,
    fun _ k => (metric_iff h).mp k.1⟩

#print axioms overlap_fits
#print axioms metric_iff
#print axioms echo_form
#print axioms echo_iff
#print axioms recover

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
