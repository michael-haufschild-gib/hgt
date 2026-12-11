import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SparseWalsh
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Uniform real and integral tests on the entire Walsh family -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open SparseWalsh
noncomputable section
open scoped Classical

/-- Cancelling all the moments would require more than the entire cube. -/
private theorem nonzero_even {I : Type*} [Fintype I] (c : (I→Bool)→ℤ)
    (hc : c≠0) (hz : ∑ i,c i=0) :
    ∃ S : Finset I, S.Nonempty ∧ 2≤|moment c S| := by
  have h : ¬∀ S : Finset I, S.card≤Fintype.card I → moment c S=0 := by
    intro h
    have hle := (support_lower (Fintype.card I) c hc h).trans (card_le_univ _)
    simp only [Fintype.card_fun,Fintype.card_bool,pow_succ] at hle
    have := Nat.two_pow_pos (Fintype.card I)
    omega
  push Not at h
  obtain ⟨S,_,hn⟩ := h
  refine ⟨S,nonempty_iff_ne_empty.mpr (fun he => hn (by simpa [he,moment,character] using hz)),?_⟩
  obtain ⟨m,hm⟩ := balanced_even c hz S
  by_contra! hl
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
  omega

/-- On a finite bit register we use its concrete decidable equality
to enumerate the configurations in the response. -/
theorem integer_moment {K : ℕ} (c : (Fin K→Bool)→ℤ) (hc : c≠0) (hz : ∑ i,c i=0) :
    ∃ S : Finset (Fin K), S.Nonempty ∧ 2≤|∑ x,(c x:ℝ)*zSetSign S x| := by
  have h := nonzero_even c hc
  unfold moment at h
  have hinst : (fun a b : Fin K => Classical.propDecidable (a=b))= (inferInstance : DecidableEq (Fin K)) :=
    Subsingleton.elim _ _
  rw [hinst] at h
  obtain ⟨S,hS,hm⟩ := h hz
  have hreal : 2≤|((∑ x,c x*character S x:ℤ):ℝ)| := by exact_mod_cast hm
  simp only [Int.cast_sum,Int.cast_mul,character_real] at hreal
  exact ⟨S,hS,hreal⟩

private theorem walsh_kernel {K : ℕ} (x y : Fin K→Bool) :
    ∑ S : Finset (Fin K), zSetSign S x*zSetSign S y = if x=y then (2:ℝ)^K else 0 := by
  classical
  let a (i : Fin K) := (if x i then (-1:ℝ) else 1)*(if y i then -1 else 1)
  have hh : ∑ S : Finset (Fin K), zSetSign S x*zSetSign S y=∏ i, (a i+1) := by
    rw [prod_add]
    simp only [a,prod_const_one,mul_one,prod_mul_distrib,zSetSign]
    rw [show (univ : Finset (Finset (Fin K)))=univ.powerset by ext S; simp]
  rw [hh]
  by_cases he : x=y
  · subst y
    have ha (i) : a i+1=2 := by cases hx : x i <;> norm_num [a,hx]
    simp [ha]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [a]

/-- The square response averaged over Walsh directions is the squared
Euclidean norm of the charge. -/
theorem walsh_parseval {K : ℕ} (c : (Fin K→Bool)→ℝ) :
    ∑ S : Finset (Fin K), (∑ x,c x*zSetSign S x)^2=(2:ℝ)^K * ∑ x,(c x)^2 := by
  classical
  have he (S : Finset (Fin K)) :
      (∑ x,c x*zSetSign S x)^2=∑ x,∑ y,(c x*c y)*(zSetSign S x*zSetSign S y) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [←mul_sum,walsh_kernel]
  simp [mul_ite,sq,mul_comm]

/-- Uniform quantitative detection in a nonconstant direction. -/
theorem real_moment {K : ℕ} (c : (Fin K→Bool)→ℝ) (hz : ∑ x,c x=0) (hp : 0<∑ x,(c x)^2) :
    ∃ S : Finset (Fin K), S.Nonempty ∧ (∑ x,(c x)^2)≤(∑ x,c x*zSetSign S x)^2 := by
  classical
  by_contra! h
  have hlt (S : Finset (Fin K)) : (∑ x,c x*zSetSign S x)^2 < ∑ x,(c x)^2 := by
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simpa [zSetSign,hz] using hp
    · exact h S hne
  have hs := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Finset (Fin K))).Nonempty)
    (fun S _ => hlt S)
  rw [walsh_parseval,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul] at hs
  push_cast at hs
  exact hs.false

#print axioms integer_moment
#print axioms walsh_parseval
#print axioms real_moment
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
