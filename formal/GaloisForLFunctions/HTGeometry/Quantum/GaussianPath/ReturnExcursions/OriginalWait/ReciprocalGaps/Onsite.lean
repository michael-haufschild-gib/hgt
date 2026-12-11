import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.BinaryPhases

/-! # Isolating one prescribed collision from an anchored onsite spectrum -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset

abbrev Bits (K : ℕ) := Fin K → Bool

def spin (b : Bool) : ℝ := if b then -1 else 1

def onsite {K : ℕ} (h : Fin K → ℝ) (a : Bits K) : ℝ := ∑ i, spin (a i)*h i

private def flips {K : ℕ} (a x : Bits K) := fun i => xor (a i) (x i)
private def code {K : ℕ} (a x : Bits K) := Nat.ofBits (flips a x)

private theorem code_injective {K : ℕ} (a : Bits K) : Function.Injective (code a) := by
  intro x y h
  funext i
  have he := congrArg (fun u : ℕ => u.testBit i) h
  rw [show (code a x).testBit i = flips a x i from Nat.testBit_ofBits_lt _ i.val i.isLt,
    show (code a y).testBit i = flips a y i from Nat.testBit_ofBits_lt _ i.val i.isLt] at he
  cases ha : a i <;> cases hx : x i <;> cases hy : y i <;> simp_all [flips]

private def base {K : ℕ} (a : Bits K) (i : Fin K) : ℝ := spin (a i)*2^i.val

private theorem base_gap {K : ℕ} (a x : Bits K) :
    onsite (base a) a - onsite (base a) x = 2*(code a x:ℝ) := by
  rw [onsite,onsite,←sum_sub_distrib,code,SpectralSorting.binary_sum]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  cases ha : a i <;> cases hx : x i <;> simp [base,flips,spin,ha,hx] <;> ring

/-- A single longitudinal field adjustment makes just the prescribed pair equal
among all pairs incident to the anchor. -/
theorem isolate {K : ℕ} (a b : Bits K) (hab : a ≠ b) :
    ∃ h : Fin K → ℝ, ∀ x, onsite h a = onsite h x ↔ x=a ∨ x=b := by
  classical
  obtain ⟨p,hp⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
  let c : ℝ := code a b
  let h (i : Fin K) := base a i - if i=p then spin (a p)*c else 0
  have energy (x : Bits K) : onsite h x = onsite (base a) x - spin (x p)*(spin (a p)*c) := by
    simp only [onsite,h,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  have gap (x : Bits K) : onsite h a - onsite h x =
      2*((code a x:ℝ) - if a p=x p then 0 else c) := by
    rw [energy,energy,show ∀ u v w z : ℝ, u-v-(w-z)=(u-w)-(v-z) from fun _ _ _ _ => by ring,
      base_gap]
    cases ha : a p <;> cases hx : x p <;> simp [spin] <;> ring
  have iz : code a a=0 := by
    have hz := base_gap a a
    rw [sub_self] at hz
    exact_mod_cast (show (code a a:ℝ)=0 by linarith only [hz])
  refine ⟨h,fun x => ⟨fun hx => ?_,?_⟩⟩
  · have hg := gap x
    rw [hx,sub_self] at hg
    by_cases hp' : a p = x p
    · left
      apply code_injective a
      rw [if_pos hp',sub_zero] at hg
      rw [iz]
      exact_mod_cast (show (code a x:ℝ)=0 by linarith only [hg])
    · right
      apply code_injective a
      rw [if_neg hp'] at hg
      exact_mod_cast (show (code a x:ℝ)=(code a b:ℝ) by dsimp only [c] at hg; linarith only [hg])
  · rintro (ha|hb)
    · rw [ha]
    · rw [hb]
      apply sub_eq_zero.mp
      rw [gap,if_neg hp,show (code a b:ℝ)=c from rfl,sub_self,mul_zero]

#print axioms isolate
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
