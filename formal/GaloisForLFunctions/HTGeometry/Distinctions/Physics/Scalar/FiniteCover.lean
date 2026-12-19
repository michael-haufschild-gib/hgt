import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Signs
import Mathlib.Data.Set.Finite.Lattice

/-!
# A finite cover of relations by detuning kernels

A finite collection of linear tests, at least one of which vanishes on
each balanced relation, contains a fixed test vanishing on all of them.
-/

open scoped Classical

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

variable {X I : Type*} [Fintype X] {A : (X → ℤ) →+ ℝ} {B : I → (X → ℤ) →+ ℝ}

omit [Fintype X] in
private theorem exceptional_line (f : (X → ℤ) →+ ℝ) (x y : X → ℤ)
    (h : ¬(f x = 0 ∧ f y = 0)) : {n : ℤ | f (x + n • y) = 0}.Finite := by
  apply Set.Subsingleton.finite
  intro n a m b
  change f (x + n • y) = 0 at a
  change f (x + m • y) = 0 at b
  rw [map_add,map_zsmul,zsmul_eq_mul] at a b
  have d : ((n : ℝ) - (m : ℝ)) * f y = 0 := by
    rw [sub_mul,sub_eq_zero]
    exact add_left_cancel (a.trans b.symm)
  rcases mul_eq_zero.mp d with e|e
  · exact Int.cast_injective (sub_eq_zero.mp e)
  rw [e,mul_zero,add_zero] at a
  exact (h ⟨a,e⟩).elim

private theorem avoid (fail : ∀ i, ∃ z, Accept A z ∧ B i z ≠ 0) (s : Finset I) :
    ∃ z, Accept A z ∧ ∀ i ∈ s, B i z ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [Accept],by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,a⟩ := ih
    obtain ⟨y,hy,b⟩ := fail i
    let bad := fun j => {n : ℤ | B j (x + n • y) = 0}
    have few (j : I) (t : j ∈ (↑(insert i s : Finset I) : Set I)) : (bad j).Finite := by
      apply exceptional_line
      rintro ⟨p,q⟩
      rcases mem_insert.mp t with rfl|m
      · exact b q
      exact a j m p
    obtain ⟨n,g⟩ := ((insert i s).finite_toSet.biUnion few).exists_notMem
    refine ⟨x + n • y,⟨?_,?_⟩,fun j t e => g (Set.mem_biUnion t e)⟩
    · simp only [Pi.add_apply,Pi.smul_apply,sum_add_distrib]
      simp only [zsmul_eq_mul,← mul_sum,hx.1,hy.1,mul_zero,add_zero]
    rw [map_add,map_zsmul,hx.2,hy.2,smul_zero,add_zero]

theorem finite_cover [Fintype I] (h : ∀ z, Accept A z → ∃ i, B i z = 0) :
    ∃ i, ∀ z, Accept A z → B i z = 0 := by
  by_contra! f
  obtain ⟨z,p,a⟩ := avoid f univ
  obtain ⟨i,b⟩ := h z p
  exact a i (mem_univ _) b

#print axioms finite_cover

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
