import GaloisForLFunctions.HTGeometry.Distinctions.HiddenReturns
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Existence of continuous dynamics at any complex rate

One derivative at the identity and the group law suffice to
obtain the evolution equation. The explicit spectral family
has that derivative at every scale.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def flow (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (c : ℂ) (t : ℝ) :=
  phase X k (Complex.exp (c * (t : ℂ)))

def Tangent (U : ℝ → Kernel X k) (D : Kernel X k) (t : ℝ) :=
  ∀ s u, HasDerivAt (fun r => U r s u) (D s u) t

def Homogeneous (U : ℝ → Kernel X k) := U 0 = 1 ∧ ∀ s t, U (s+t) = U s * U t

def Solves (D : Kernel X k) (U : ℝ → Kernel X k) :=
  U 0 = 1 ∧ ∀ t, Tangent U (D * U t) t

variable {c : ℂ} {D : Kernel X k} {U : ℝ → Kernel X k}

theorem flow_zero (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (c : ℂ) :
    flow X k c 0 = 1 := by
  rw [flow,Complex.ofReal_zero,mul_zero,Complex.exp_zero,phase_one]

theorem flow_group (m : 2*k ≤ Fintype.card X) (c : ℂ) : Homogeneous (flow X k c) := by
  refine ⟨flow_zero _ _ _,fun s t => ?_⟩
  rw [flow,Complex.ofReal_add,mul_add,Complex.exp_add,phase_mul m]
  rfl

theorem flow_add (m : 2*k ≤ Fintype.card X) (c d : ℂ) (t : ℝ) :
    flow X k (c+d) t = flow X k c t * flow X k d t := by
  rw [flow,add_mul,Complex.exp_add,phase_mul m]
  rfl

theorem flow_star (c : ℂ) (t : ℝ) : (flow X k c t)ᴴ = flow X k (star c) t := by
  rw [flow,phase_adjoint,flow,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal]

theorem flow_inverse (m : 2*k ≤ Fintype.card X) (c : ℂ) (t : ℝ) :
    flow X k c t * flow X k (-c) t = 1 := by
  rw [← flow_add m,add_neg_cancel,flow,zero_mul,Complex.exp_zero,phase_one]

theorem flow_time (r t : ℝ) :
    flow X k ((r : ℂ)*Complex.I) t = evolution X k (r*t) := by
  rw [flow,evolution,turn,Complex.ofReal_mul,mul_right_comm]

theorem exp_tangent (c : ℂ) (d : ℕ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * t)^d) (c * d) 0 := by
  have a : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    exact (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).congr_deriv Complex.ofReal_one
  simp only [← Complex.exp_nat_mul]
  apply ((a.const_mul c).const_mul (d : ℂ)).cexp.congr_deriv
  rw [Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero,one_mul,mul_one,mul_comm]

theorem flow_tangent (m : 2*k ≤ Fintype.card X) (c : ℂ) :
    Tangent (flow X k c) (c • lap X k) 0 := by
  intro s u
  simp only [flow,phase,mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have h (i : ℕ) := (exp_tangent c (freq (Fintype.card X) i)).mul_const (modes X k i s u)
  apply (HasDerivAt.fun_sum (u := range (k+1)) (fun i _ => h i)).congr_deriv
  rw [decompose m,Matrix.sum_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,smul_eq_mul,energy,mul_assoc]

omit [DecidableEq X] in
theorem Tangent.mul_const {t : ℝ} (h : Tangent U D t) (M : Kernel X k) :
    Tangent (fun s => U s * M) (D * M) t := by
  intro s u
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (h s j).mul_const (M j u)

theorem Homogeneous.solves (g : Homogeneous U) (h : Tangent U D 0) : Solves D U := by
  refine ⟨g.1,fun t s u => ?_⟩
  have d := h.mul_const (U t) s u
  have f : (fun r => (U r * U t) s u) = fun r => U (r+t) s u :=
    funext fun r => by rw [g.2]
  rw [f] at d
  have w (r : ℝ) : U (r-t+t) s u = U r s u := by rw [sub_add_cancel]
  have e := HasDerivAt.comp_sub_const (f := fun r => U (r+t) s u) t t (by rw [sub_self]; exact d)
  simpa only [w] using e

theorem solves_flow (m : 2*k ≤ Fintype.card X) (c : ℂ) :
    Solves (c • lap X k) (flow X k c) :=
  (flow_group m c).solves (flow_tangent m c)

#print axioms flow_group
#print axioms flow_star
#print axioms flow_inverse
#print axioms flow_time
#print axioms flow_tangent
#print axioms Homogeneous.solves
#print axioms solves_flow

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
