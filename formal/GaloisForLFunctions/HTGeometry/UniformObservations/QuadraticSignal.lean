import GaloisForLFunctions.HTGeometry.UniformObservations.PairReading

/-!
# Testing the fundamental identity on an untyped signal

The map Q(x)y contracts the kernel at x against the conjugate of y.
Its dependence on x can have many different degrees. The identity
Q(Q(x)y)z = Q(x)(Q(y)(Q(x)z)) applied at the constant input one
counts activations. The two smallest masks force reciprocal exchange.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

open Activation

variable {E : Type*} [Fintype E] {N : Set (Set E)}

def Q (N : Set (Set E)) (x y : E → ℂ) (i : E) :=
  ∑ j, signal N x i j * conj (y j)

/-- The fundamental identity makes sense even before quadraticity. -/
def Fundamental {V : Type*} (q : V → V → V) : Prop :=
  ∀ x y z, q (q x y) z = q x (q y (q x z))

theorem column (N : Set (Set E)) (x : E → ℂ) (j i : E) :
    Q N x (indicator {j}) i = signal N x i j := by
  simp only [Q,indicator,Set.mem_singleton_iff,apply_ite (conj : ℂ → ℂ),map_one,map_zero,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem diagonal (N : Set (Set E)) (x : E → ℂ) (i : E) :
    Q N x (indicator {i}) i = x i * x i := by
  rw [column,signal,Matrix.of_apply,if_pos (show Touch N i i from .inl rfl)]

theorem all_one (N : Set (Set E)) (i j : E) : signal N 1 i j = 1 := by
  simp only [signal,Matrix.of_apply,Pi.one_apply,one_mul,prod_const_one,ite_self]

theorem at_one (N : Set (Set E)) (y : E → ℂ) (i : E) :
    Q N 1 y i = ∑ j, conj (y j) := by simp only [Q,all_one,one_mul]

theorem one_column (N : Set (Set E)) (i : E) : Q N 1 (indicator {i}) = 1 :=
  funext fun j => by rw [column,all_one,Pi.one_apply]

theorem mask_sum (N : Set (Set E)) (s : Finset E) (i : E) :
    Q N 1 (indicator (s : Set E)) i = (s.card : ℂ) := by
  simp only [at_one,indicator,mem_coe,apply_ite (conj : ℂ → ℂ),map_one,map_zero,sum_boole,
    filter_mem_eq_inter,univ_inter]

theorem mask_active (N : Set (Set E)) (s : Set E) (i : E) :
    Q N 1 (Q N (indicator s) 1) i = ((active N s).card : ℂ) := by
  rw [at_one,active,← sum_boole,Fintype.sum_prod_type]
  simp only [Q,signal_mask,Passage.mask,Matrix.of_apply,Pi.one_apply,map_one,mul_one,
    map_sum,apply_ite (conj : ℂ → ℂ),map_zero]

theorem count_at (N : Set (Set E)) (s : Finset E) (i : E) :
    Q N (Q N 1 (indicator (s : Set E))) (indicator {i}) i =
      Q N 1 (Q N (indicator (s : Set E)) (Q N 1 (indicator {i}))) i ↔
        (active N (s : Set E)).card = s.card^2 := by
  rw [diagonal,mask_sum,one_column,mask_active,← pow_two,eq_comm]
  norm_cast

theorem counts (f : Fundamental (Q N)) : Counts N := by
  have a (s : Finset E) (i : E) := (count_at N s i).mp
    (congrFun (f 1 (indicator (s : Set E)) (indicator {i})) i)
  constructor
  · intro x
    simpa only [coe_singleton,card_singleton,one_pow] using a {x} x
  intro x y n
  have t := a {x,y} x
  rw [coe_pair,card_pair (fun e => n (.inl e))] at t
  exact t

/-- No degree condition is imposed on the original monomials. -/
theorem exchange (f : Fundamental (Q N)) : Pairs N := (counts f).pairs

theorem single_fixed (p : Pairs N) (o : E) : Fixed N (indicator {o}) := by
  apply (p.lossless.maximal_iff _).mp
  simpa only [one_smul,Peak] using Projective.single_peak p o 1

theorem at_fixed {x : E → ℂ} (h : Fixed N x) (w : E → ℂ) :
    Q N x w = Intrinsic.overlap x w • x := by
  funext i
  rw [Q,Pi.smul_apply,smul_eq_mul,Intrinsic.overlap,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [h]
  ac_rfl

theorem at_site (p : Pairs N) (o : E) (w : E → ℂ) :
    Q N (indicator {o}) w = conj (w o) • indicator {o} := by
  rw [at_fixed (single_fixed p o)]
  simp only [Intrinsic.overlap,indicator,Set.mem_singleton_iff,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true]

theorem scale_second (N : Set (Set E)) (x y : E → ℂ) (c : ℂ) :
    Q N x (c • y) = conj c • Q N x y := by
  funext i
  simp only [Q,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_left_comm (conj c)]

#print axioms count_at
#print axioms counts
#print axioms exchange
#print axioms at_fixed
#print axioms at_site

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic
