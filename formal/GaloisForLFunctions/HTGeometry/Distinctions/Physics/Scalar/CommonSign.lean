import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Signs
import Mathlib.Data.Set.Finite.Lattice

/-!
# Common signs for an entire lattice

Integer lines in a relation lattice avoid finitely many proper intersections
with other signed relation lattices. Thus equality of the absolute profiles
already selects one reflection working simultaneously on every vector.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

private theorem two_roots {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {a b : R} {n m : ℤ} (e : n ≠ m) (h : a + (n : R) * b = 0)
    (k : a + (m : R) * b = 0) : a = 0 ∧ b = 0 := by
  have d : ((n : R) - (m : R)) * b = 0 := by
    rw [sub_mul,sub_eq_zero]
    exact add_left_cancel (h.trans k.symm)
  have t := (mul_eq_zero.mp d).resolve_left
    (fun u => e (Int.cast_injective (sub_eq_zero.mp u)))
  rw [t,mul_zero,add_zero] at h
  exact ⟨h,t⟩

variable {X : Type*} [Fintype X] {A B : (X → ℤ) →+ ℝ} {x y : X → ℤ}

private theorem on_line (A : (X → ℤ) →+ ℝ) (x y : X → ℤ) (n : ℤ) :
    Accept A (x + n • y) ↔
      (∑ i, x i) + (n : ℤ) * ∑ i, y i = 0 ∧ A x + (n : ℝ) * A y = 0 := by
  simp only [Accept,Pi.add_apply,Pi.smul_apply,map_add,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id,sum_add_distrib,← mul_sum]

omit [Fintype X] in
private theorem signed_line (σ : X → Bool) (x y : X → ℤ) (n : ℤ) :
    signed σ (x + n • y) = signed σ x + n • signed σ y := by
  funext i
  cases h : σ i <;> simp [signed,h,add_comm]

private theorem exceptional (σ : X → Bool)
    (h : ¬(Accept B (signed σ x) ∧ Accept B (signed σ y))) :
    {n : ℤ | Accept B (signed σ (x + n • y))}.Finite := by
  apply Set.Subsingleton.finite
  intro n hn m hm
  change Accept B (signed σ (x + n • y)) at hn
  change Accept B (signed σ (x + m • y)) at hm
  rw [signed_line,on_line] at hn hm
  by_contra e
  have u := two_roots (R := ℤ) (a := ∑ i, signed σ x i) (b := ∑ i, signed σ y i) e
    (by simpa only [Int.cast_id] using hn.1) (by simpa only [Int.cast_id] using hm.1)
  have v := two_roots e hn.2 hm.2
  exact h ⟨⟨u.1,v.1⟩,⟨u.2,v.2⟩⟩

/-- A finite family of reflections each missing some relation misses one in common. -/
private theorem evade (h : ∀ σ, ∃ z, Accept A z ∧ ¬Accept B (signed σ z))
    (s : Finset (X → Bool)) : ∃ z, Accept A z ∧ ∀ σ ∈ s, ¬Accept B (signed σ z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [Accept],by simp⟩
  | @insert σ s _ ih =>
    obtain ⟨x,hx,miss⟩ := ih
    obtain ⟨y,hy,ny⟩ := h σ
    let bad (τ : X → Bool) := {n : ℤ | Accept B (signed τ (x + n • y))}
    have few (τ : X → Bool) (t : τ ∈ (↑(insert σ s : Finset (X → Bool)) : Set _)) :
        (bad τ).Finite := by
      apply exceptional
      rintro ⟨a,b⟩
      rcases mem_insert.mp t with rfl|m
      · exact ny b
      exact miss _ m a
    obtain ⟨n,good⟩ := ((insert σ s).finite_toSet.biUnion few).exists_notMem
    refine ⟨x + n • y,(on_line _ _ _ _).mpr ?_,fun τ t b => good (Set.mem_biUnion t b)⟩
    simp only [hx.1,hy.1,hx.2,hy.2,mul_zero,add_zero,and_self]

variable [DecidableEq X]

theorem common_inclusion (h : ∀ z, Accept A z → ∃ σ, Accept B (signed σ z)) :
    ∃ σ, ∀ z, Accept A z → Accept B (signed σ z) := by
  by_contra! k
  obtain ⟨z,a,b⟩ := evade k univ
  obtain ⟨σ,t⟩ := h z a
  exact b σ (mem_univ _) t

/-- The support of all sign counts fixes the lattice up to one common sign vector. -/
theorem common_sign (h : ∀ z, 0 < signCount A z ↔ 0 < signCount B z) :
    ∃ σ, ∀ z, Accept A z ↔ Accept B (signed σ z) := by
  obtain ⟨σ,a⟩ := common_inclusion (A := A) (B := B) fun z hz =>
    (signCount_pos B z).mp ((h z).mp ((signCount_pos A z).mpr ⟨fun _ => false,hz⟩))
  obtain ⟨τ,b⟩ := common_inclusion (A := B) (B := A) fun z hz =>
    (signCount_pos A z).mp ((h z).mpr ((signCount_pos B z).mpr ⟨fun _ => false,hz⟩))
  refine ⟨σ,fun z => ⟨a z,fun hz => ?_⟩⟩
  have w := b _ (a _ (b _ hz))
  rwa [signed_comm σ τ,signed_signed,signed_signed] at w

theorem all_counts_iff :
    (∀ z, signCount A z = signCount B z) ↔
      ∃ σ, ∀ z, Accept A z ↔ Accept B (signed σ z) := by
  refine ⟨fun h => common_sign fun z => by rw [h],?_⟩
  rintro ⟨σ,h⟩ z
  rw [← signCount_signed B σ z]
  apply sum_congr rfl
  intro τ _
  simp only [indicator,h,signed_comm σ τ]

#print axioms common_inclusion
#print axioms common_sign
#print axioms all_counts_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
