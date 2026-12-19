import GaloisForLFunctions.HTGeometry.UniformObservations.Signals

/-!
# The exact deficit of the scalar return

Under the pair test the scalar return is real. Its shortfall from
the square of the input mass is half a sum of squares. Equality says
that the products of the amplitudes are invariant under every exchange.
No coordinates or direction are used in the definition of the scalar.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)}

/-- Inner product with the observed cubic return. -/
def returned (N : Set (Set E)) (z : E → ℂ) : ℂ := ∑ x, echo N z x * conj (z x)

def defect (N : Set (Set E)) (z : E → ℂ) : ℝ :=
  ∑ p : E × E, normSq (signal N z p.1 p.2 - z p.1 * z p.2)

def Fixed (N : Set (Set E)) (z : E → ℂ) : Prop :=
  ∀ x y, signal N z x y = z x * z y

theorem returned_eq (N : Set (Set E)) (z : E → ℂ) :
    returned N z = ∑ p : E × E, signal N z p.1 p.2 * conj (z p.1 * z p.2) := by
  rw [returned,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [signal_echo,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul,mul_assoc,mul_comm (conj (z y))]

theorem Activation.Pairs.real_return (h : Pairs N) (z : E → ℂ) :
    conj (returned N z) = returned N z := by
  rw [returned_eq,map_sum]
  refine Fintype.sum_equiv h.perm _ _ (fun p => ?_)
  have back : h.perm (h.perm p) = p := h.twice p
  rw [map_mul,conj_conj,h.signal_perm,h.signal_perm,back,mul_comm]

theorem defect_nonneg (N : Set (Set E)) (z : E → ℂ) : 0 ≤ defect N z :=
  sum_nonneg fun _ _ => normSq_nonneg _

theorem defect_zero (N : Set (Set E)) (z : E → ℂ) : defect N z = 0 ↔ Fixed N z := by
  unfold defect
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _)]
  simp only [mem_univ,forall_const,normSq_eq_zero,sub_eq_zero]
  exact ⟨fun h x y => h (x,y),fun h p => h _ _⟩

theorem Lossless.identity (h : Lossless N) (z : E → ℂ) :
    defect N z = 2 * ((mass z)^2 - (returned N z).re) := by
  rw [returned_eq,Complex.re_sum]
  unfold defect
  simp only [normSq_sub,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  rw [square_mass,show (∑ p : E × E, normSq (signal N z p.1 p.2)) = (mass z)^2 from h z,
    ← two_mul,mul_sub]

theorem Lossless.upper (h : Lossless N) (z : E → ℂ) :
    (returned N z).re ≤ (mass z)^2 := by
  have n := defect_nonneg N z
  rw [h.identity] at n
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp n)

theorem Lossless.maximal_iff (h : Lossless N) (z : E → ℂ) :
    (returned N z).re = (mass z)^2 ↔ Fixed N z := by
  rw [← defect_zero,h.identity,mul_eq_zero,or_iff_right two_ne_zero,sub_eq_zero,eq_comm]

/-- This argument is scalar and does not assume that the system has
two coordinate directions. -/
theorem Lossless.eigen_iff (h : Lossless N) (z : E → ℂ) :
    echo N z = (mass z : ℂ) • z ↔ Fixed N z := by
  constructor
  · intro e
    apply (h.maximal_iff z).mp
    have p : returned N z = (mass z : ℂ) * (mass z : ℂ) := by
      rw [returned,e]
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_conj,← Finset.mul_sum,
        ← Complex.ofReal_sum,mass]
    rw [p,← Complex.ofReal_mul,Complex.ofReal_re,pow_two]
  · intro f
    funext x
    rw [signal_echo,Pi.smul_apply,smul_eq_mul]
    simp only [f x,mul_assoc,mul_conj,← Finset.mul_sum,← Complex.ofReal_sum,mass]
    exact mul_comm _ _

#print axioms Activation.Pairs.real_return
#print axioms Lossless.identity
#print axioms Lossless.upper
#print axioms Lossless.maximal_iff
#print axioms Lossless.eigen_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
