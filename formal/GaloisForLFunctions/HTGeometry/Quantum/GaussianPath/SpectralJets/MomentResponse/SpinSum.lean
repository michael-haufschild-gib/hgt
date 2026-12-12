import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Alternation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Extracting field powers from odd moments of independent signs -/

open Real Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
variable {K : ℕ}

def spin (j : Fin K) (x : Fin K → Bool) : ℝ := if x j then -1 else 1

def energy (z : Fin K → ℝ) (x : Fin K → Bool) := ∑ j, z j * spin j x

def partition (z : Fin K → ℝ) (t : ℝ) := ∑ x, exp (energy z x*t)

private def marked (z : Fin K → ℝ) (j : Fin K) (t : ℝ) :=
  ∑ x, spin j x * exp (energy z x*t)

private def flip (j : Fin K) : Equiv.Perm (Fin K → Bool) where
  toFun x i := if i=j then !(x i) else x i
  invFun x i := if i=j then !(x i) else x i
  left_inv x := by funext i; by_cases hi : i=j <;> simp [hi]
  right_inv x := by funext i; by_cases hi : i=j <;> simp [hi]

private theorem rest (z : Fin K → ℝ) (j : Fin K) (x : Fin K → Bool) :
    energy z (flip j x) - z j * spin j (flip j x) = energy z x - z j * spin j x := by
  unfold energy
  rw [←sum_erase_add _ _ (mem_univ j),←sum_erase_add univ (fun i => z i * spin i x)
    (mem_univ j),add_sub_cancel_right,add_sub_cancel_right]
  exact sum_congr rfl fun i hi => by simp [spin,flip,(mem_erase.mp hi).1]

private theorem one_spin (z : Fin K → ℝ) (j : Fin K) (x : Fin K → Bool) (t : ℝ) :
    spin j x * exp (energy z x*t) * cosh (z j*t) - exp (energy z x*t)*sinh (z j*t) =
      spin j x * exp ((energy z x-z j*spin j x)*t) := by
  rw [sub_mul,sub_eq_add_neg (energy z x*t),Real.exp_add,cosh_eq,sinh_eq]
  unfold spin
  cases x j <;> simp only [Bool.false_eq_true,if_true,if_false,mul_neg_one,mul_one,
    neg_mul,neg_neg] <;> ring

/-- Pairing configurations differing at j isolates its response. -/
private theorem factor (z : Fin K → ℝ) (j : Fin K) :
    marked z j = (fun t => tanh (z j*t)) * partition z := by
  funext t
  rw [Pi.mul_apply,tanh_eq_sinh_div_cosh,div_mul_eq_mul_div,mul_comm,
    eq_div_iff (cosh_pos _).ne',←sub_eq_zero]
  simp only [marked,partition,sum_mul,←sum_sub_distrib,one_spin]
  let g (x : Fin K → Bool) := spin j x * exp ((energy z x - z j*spin j x)*t)
  have h (x) : g (flip j x) = -g x := by
    have hs : spin j (flip j x) = -spin j x := by cases hy : x j <;> simp [spin,flip,hy]
    dsimp only [g]
    rw [rest,hs,neg_mul]
  have hh := Equiv.sum_comp (flip j) g
  simp only [h,sum_neg_distrib] at hh
  change ∑ x, g x = 0
  linarith only [hh]

def moment (z : Fin K → ℝ) (n : ℕ) (j : Fin K) :=
  ∑ x, spin j x * energy z x ^ n

private theorem marked_deriv (z : Fin K → ℝ) (j : Fin K) (n : ℕ) :
    iteratedDeriv n (marked z j) 0 = moment z n j := by
  unfold marked
  rw [iteratedDeriv_fun_sum (f := fun x t => spin j x * exp (energy z x*t)) (by intros; fun_prop)]
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_exp_const_mul,mul_zero,exp_zero,
    mul_one,moment]

theorem moment_expansion (z : Fin K → ℝ) (j : Fin K) (n : ℕ) :
    moment z n j = ∑ k ∈ range (n+1),
      (n.choose k:ℝ) * (z j ^ k * iteratedDeriv k tanh 0) *
        iteratedDeriv (n-k) (partition z) 0 := by
  have hp : ContDiff ℝ n (partition z) := by unfold partition; fun_prop
  have ht : ContDiff ℝ n (fun t => tanh (z j*t)) := tanh_smooth.comp (by fun_prop : ContDiff ℝ n (fun t => z j*t))
  rw [←marked_deriv,factor,iteratedDeriv_mul ht.contDiffAt hp.contDiffAt]
  simp only [iteratedDeriv_comp_const_mul tanh_smooth,mul_zero]

theorem partition_ne (z : Fin K → ℝ) : partition z 0 ≠ 0 :=
  (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne'

#print axioms moment_expansion
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
