import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Onsite
import GaloisForLFunctions.HTGeometry.ActionValueProduct
import Mathlib.Algebra.MvPolynomial.Funext

/-! # The cleared reciprocal-gap relation on all labelings of a diagonal path -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {I : Type*} [Fintype I]
abbrev Row (a : I) := {j : I // j ≠ a}

/-- Numerator after multiplying an anchored reciprocal relation by all its gaps. -/
def numerator {R : Type*} [CommRing R] (E : I → R) (a : I) (c : Row a → R) : R :=
  ∑ j, c j * ∏ k ∈ univ.erase j, (E a-E k.val)

theorem map_numerator {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : I → R) (a : I) (c : Row a → R) :
    f (numerator E a c)=numerator (f ∘ E) a (f ∘ c) := by
  simp only [numerator,map_sum,map_mul,map_prod,map_sub,Function.comp_apply]

theorem numerator_of_relation (E : I → ℝ) (hi : Function.Injective E) (a : I)
    (c : Row a → ℝ) (h : ∑ j, c j*(E a-E j.val)⁻¹=0) :
    numerator E a c=0 := by
  let g (j : Row a) := E a-E j.val
  have hn (j : Row a) : g j≠0 := sub_ne_zero.mpr (fun he => j.property (hi he).symm)
  have hm := congrArg (·*(∏ k, g k)) h
  rw [sum_mul,zero_mul] at hm
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hm
  change c j*(∏ k ∈ univ.erase j, g k)=(c j*(g j)⁻¹)*(∏ k, g k)
  rw [←prod_erase_mul _ _ (mem_univ j)]
  field_simp [hn j]

private theorem single_pole (E : I → ℝ) (a : I) (c : Row a → ℝ) (b : Row a)
    (hb : c b ≠ 0) (hz : ∀ j : Row a, E a=E j.val ↔ j=b) : numerator E a c ≠ 0 := by
  let g (j : Row a) := E a-E j.val
  have zero_iff (j : Row a) : g j=0 ↔ j=b := sub_eq_zero.trans (hz j)
  change (∑ j, c j*∏ k ∈ univ.erase j, g k) ≠ 0
  rw [sum_eq_single b]
  · exact mul_ne_zero hb (prod_ne_zero_iff.mpr fun j hj => fun he => (mem_erase.mp hj).1 ((zero_iff j).mp he))
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ b⟩) ((zero_iff b).mpr rfl),mul_zero]
  · simp

private theorem isolate_numerator {K : ℕ} (s : Equiv.Perm (Bits K)) (a : Bits K)
    (c : Row a → ℝ) (hc : c ≠ 0) : ∃ h : Fin K → ℝ, numerator (onsite h ∘ s) a c ≠ 0 := by
  obtain ⟨b,hb⟩ : ∃ b : Row a, c b ≠ 0 := Function.ne_iff.mp hc
  obtain ⟨h,hh⟩ := isolate (s a) (s b.val) (fun he => b.property (s.injective he).symm)
  refine ⟨h,single_pole (onsite h ∘ s) a c b hb ?_⟩
  intro j
  change onsite h (s a)=onsite h (s j.val) ↔ j=b
  rw [hh]
  constructor
  · rintro (ha|he)
    · exact (j.property (s.injective ha)).elim
    · exact Subtype.ext (s.injective he)
  · rintro rfl
    exact Or.inr rfl

/-- A single set of fields makes every relabeling avoid the same prescribed
nonzero relation. The product of the finitely many onsite polynomials is nonzero. -/
theorem onsite_witness {K : ℕ} (a : Bits K) (c : Row a → ℝ) (hc : c ≠ 0) :
    ∃ h : Fin K → ℝ, ∀ s : Equiv.Perm (Bits K), numerator (onsite h ∘ s) a c ≠ 0 := by
  let e (x : Bits K) : MvPolynomial (Fin K) ℝ := ∑ i, C (spin (x i))*X i
  let f (s : Equiv.Perm (Bits K)) := numerator (e ∘ s) a (fun j => C (c j))
  have evalf (h : Fin K → ℝ) (s : Equiv.Perm (Bits K)) :
      eval h (f s)=numerator (onsite h ∘ s) a c := by
    rw [show f s=numerator (e ∘ s) a (fun j => C (c j)) from rfl,map_numerator]
    congr 1
    · funext j; simp only [Function.comp_apply,e,map_sum,map_mul,eval_C,eval_X,onsite]
    · funext j; simp only [Function.comp_apply,eval_C]
  have hn (s : Equiv.Perm (Bits K)) : f s≠0 := by
    obtain ⟨h,hh⟩ := isolate_numerator s a c hc
    intro hz
    exact hh (by rw [←evalf,hz,map_zero])
  have hp : ∏ s, f s ≠ 0 := prod_ne_zero_iff.mpr fun s _ => hn s
  by_contra! he
  apply hp
  apply MvPolynomial.funext
  intro h
  obtain ⟨s,hs⟩ := he h
  rw [map_prod,map_zero]
  exact prod_eq_zero (mem_univ s) ((evalf h s).trans hs)

#print axioms onsite_witness
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
