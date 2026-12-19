import GaloisForLFunctions.HTGeometry.UniformObservations.ScalarKernel
import GaloisForLFunctions.HTGeometry.UniformObservations.Distance

/-!
# Unit probes of the polarized scalar

The full kernel on amplitudes restricts on unit probes to a matrix
with diagonal two, entry one for an excluded pair and zero otherwise.
This uses just the reality condition, before there are coordinates.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)} {x y : E}

def unitAt (x : E) := indicator {x}

theorem evaluate (x : E) (f : E → ℂ) : ∑ i, f i * conj (unitAt x i) = f x := by
  simp only [unitAt,indicator,Set.mem_singleton_iff,apply_ite (conj : ℂ → ℂ),
    map_one,map_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem evaluate_two (x y : E) (c : ℂ) (f : E → ℂ) :
    ∑ i, f i * conj ((unitAt x + c • unitAt y) i) = f x + conj c * f y := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,mul_add,sum_add_distrib]
  rw [evaluate,← evaluate y f,Finset.mul_sum]
  exact congrArg (f x + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem self_signal (N : Set (Set E)) (z : E → ℂ) (x : E) :
    signal N z x x = z x * z x := by
  rw [signal,Matrix.of_apply,if_pos (show Touch N x x from .inl rfl)]

theorem unit_return (N : Set (Set E)) (x : E) : returned N (unitAt x) = 1 := by
  rw [returned,evaluate,signal_echo,evaluate,self_signal]
  simp [unitAt,indicator]

theorem off_signal (p : Pairs N) (x y : E) (z : E → ℂ)
    (off : ∀ a, a ≠ x → a ≠ y → z a = 0) :
    signal N z x y = if Touch N x y then z x * z y else 0 := by
  by_cases n : Touch N x y
  · rw [signal,Matrix.of_apply,if_pos n,if_pos n]
  obtain ⟨a,b,u⟩ := p.partner n
  have ax : a ≠ x := fun e => n (e ▸ u.right.1)
  have ay : a ≠ y := fun e => n (e ▸ u.left.1.flip)
  rw [(p.reciprocal n u).signal_eq u.1,off a ax ay,zero_mul,if_neg n]

theorem two_return (p : Pairs N) (ne : x ≠ y) {c : ℂ} (g : c * conj c = 1) :
    returned N (unitAt x + c • unitAt y) = if Touch N x y then 4 else 2 := by
  let z := unitAt x + c • unitAt y
  have l : z x = 1 := by simp [z,unitAt,indicator,ne]
  have r : z y = c := by simp [z,unitAt,indicator,ne.symm]
  have d (a) (u : a ≠ x) (v : a ≠ y) : z a = 0 := by simp [z,unitAt,indicator,u,v]
  rw [returned,evaluate_two,signal_echo,signal_echo,evaluate_two,evaluate_two]
  rw [self_signal N z x,self_signal N z y,off_signal p x y z d,off_signal p y x z (fun a u v => d a v u),
    touch_symm N y x,l,r]
  have t : conj c * c = 1 := (mul_comm _ _).trans g
  rw [← mul_assoc (conj c) c c,t,one_mul]
  by_cases u : Touch N x y <;>
    simp only [u,if_false,if_true,mul_one,one_mul,add_zero,zero_add,mul_zero,t,mul_add] <;>
    norm_num

theorem unit_kernel (p : Pairs N) (x y : E) :
    kernel (returned N) (unitAt x) (unitAt y) =
      if x = y then 2 else if Touch N x y then 1 else 0 := by
  by_cases e : x = y
  · subst y
    rw [diagonal (at_zero _),unit_return,if_pos rfl,mul_one]
  have u := two_return p e (c := 1) (by simp)
  have v := two_return p e (c := -1) (by simp)
  have a := two_return p e (c := I) (by simp)
  have b := two_return p e (c := -I) (by simp)
  rw [one_smul] at u
  rw [neg_one_smul,← sub_eq_add_neg] at v
  rw [neg_smul,← sub_eq_add_neg] at b
  rw [normalized p,average,u,v,a,b,unit_return,unit_return,if_neg e]
  split <;> norm_num

def gram (N : Set (Set E)) (x y : E) : ℂ := 2 - (distance N x y : ℂ)

theorem gram_eq (p : Pairs N) (x y : E) :
    kernel (returned N) (unitAt x) (unitAt y) = gram N x y := by
  rw [unit_kernel p,gram,distance]
  split <;> [norm_num; split <;> norm_num]

#print axioms unit_return
#print axioms two_return
#print axioms unit_kernel
#print axioms gram_eq

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
