import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Integer rank charges obtained by clearing a pivot denominator -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
noncomputable section

private def mass {I : Type*} [DecidableEq I] (a : I) (n : ℤ) (i : I) := if i=a then n else 0

/-- One pivot and j oriented gaps give a balanced integer charge on at
most 2j+2 energy labels. Repeated endpoints are combined algebraically. -/
def charge {I : Type*} [DecidableEq I] {j : ℕ} (a b : I) (f g : Fin j→I) (z : ℤ) (w : Fin j→ℤ) (i : I) :=
  mass a z i-mass b z i+∑ t,(mass (f t) (w t) i-mass (g t) (w t) i)

theorem charge_balanced {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ} (a b : I) (f g : Fin j→I)
    (z : ℤ) (w : Fin j→ℤ) : ∑ i,charge a b f g z w i=0 := by
  simp only [charge,sum_add_distrib]
  rw [sum_comm]
  simp [mass,sum_sub_distrib]

theorem charge_reading {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ} (a b : I) (f g : Fin j→I)
    (z : ℤ) (w : Fin j→ℤ) (E : I→ℝ) :
    ∑ i,(charge a b f g z w i:ℝ)*E i=(z:ℝ)*(E a-E b)+∑ t,(w t:ℝ)*(E (f t)-E (g t)) := by
  have hm (u : I) (d : ℤ) : ∑ i,(mass u d i:ℝ)*E i=(d:ℝ)*E u := by
    simp [mass,ite_mul]
  simp only [charge,Int.cast_add,Int.cast_sub,Int.cast_sum,add_mul,sub_mul,sum_mul,sum_add_distrib]
  rw [sum_comm (f:=fun i t => (mass (f t) (w t) i:ℝ)*E i-(mass (g t) (w t) i:ℝ)*E i)]
  simp only [sum_sub_distrib,hm,mul_sub]

/-- A step across any selected edge kills the pivot and every other
edge. Evaluating the charge on this step recovers its coefficient. -/
theorem path_charge_ne {I : Type*} [Fintype I] [DecidableEq I] {j m : ℕ}
    {a b : I} (hab : a≠b) (e : Fin (m+1) ≃ {i : I // i≠a}) (r : Fin j→Fin m)
    (hr : Function.Injective r) (z : ℤ) (w : Fin j→ℤ) {t : Fin j} (ht : w t≠0) :
    charge a b (fun v => (e (r v).succ).val) (fun v => (e (r v).castSucc).val) z w≠0 := by
  classical
  let p (i : Fin (m+1)) : ℝ := if (r t).val<i.val then 1 else 0
  let f (i : I) : ℝ := if h : i≠a then p (e.symm ⟨i,h⟩) else p (e.symm ⟨b,hab.symm⟩)
  have hb : f a=f b := by simp only [f,dif_neg (not_not.mpr rfl),dif_pos hab.symm]
  have hf (i) : f (e i).val=p i := by
    simp only [f,dif_pos (e i).property,Subtype.coe_eta,Equiv.symm_apply_apply]
  have hd (v : Fin j) : f (e (r v).succ).val-f (e (r v).castSucc).val=if v=t then 1 else 0 := by
    rw [hf,hf]
    simp only [p,Fin.val_succ,Fin.val_castSucc]
    rcases lt_trichotomy (r v).val (r t).val with h|h|h
    · have hne : v≠t := fun he => h.ne (by rw [he])
      rw [if_neg hne,if_neg (by omega),if_neg (by omega),sub_self]
    · have he := hr (Fin.ext h)
      simp [he]
    · have hne : v≠t := fun he => h.ne (by rw [he])
      rw [if_neg hne,if_pos (by omega),if_pos h,sub_self]
  intro hz
  have he := charge_reading a b (fun v => (e (r v).succ).val) (fun v => (e (r v).castSucc).val) z w f
  rw [hz,hb,sub_self,mul_zero,zero_add] at he
  simp only [Pi.zero_apply,Int.cast_zero,zero_mul,sum_const_zero,hd,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true] at he
  exact ht (by exact_mod_cast he.symm)

#print axioms charge_reading
#print axioms path_charge_ne
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
