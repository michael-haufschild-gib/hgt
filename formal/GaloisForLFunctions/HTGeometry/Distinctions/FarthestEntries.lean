import GaloisForLFunctions.HTGeometry.Distinctions.SpectralAlgebra

/-!
# Shortest histories fix the far entries of all spectral projections

A product of affine factors killing the other frequencies is a
multiple of one projection. At the largest distance only the top
power contributes. Its coefficient counts shortest histories.
This works for the full projection of a multiple eigenvalue.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def roots (X : Type*) [Fintype X] (B : Finset ℕ) (i : ℕ) :=
  ∏ j ∈ B, (energy X j - energy X i)

def eliminate (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (B : Finset ℕ) :=
  mix X k (roots X B)

theorem eliminate_empty (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    eliminate X k ∅ = 1 := by
  have h : roots X ∅ = fun _ => 1 := funext fun _ => prod_empty
  rw [eliminate,h,mix_one]

theorem eliminate_insert (m : 2*k ≤ Fintype.card X) {B : Finset ℕ} (a : j ∉ B) :
    eliminate X k (insert j B) =
      (energy X j • (1 : Kernel X k) - lap X k) * eliminate X k B := by
  symm
  apply by_modes
  intro i h
  rw [eliminate,Matrix.mul_assoc,mix_eval m h,Matrix.mul_smul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,modes_left m h,← sub_smul,smul_smul]
  rw [roots,roots,prod_insert a,mul_comm]

theorem shifted (c : ℂ) :
    c • (1 : Kernel X k) - lap X k =
      (c - (valency (Fintype.card X) k : ℂ)) • (1 : Kernel X k) + step X k ℂ := by
  rw [lap,sub_smul,sub_sub_eq_add_sub,add_comm,add_sub_assoc,add_comm]

theorem outside (m : 2*k ≤ Fintype.card X) (B : Finset ℕ)
    (s t : State X k) (h : B.card ≤ gap s t) :
    eliminate X k B s t = (step X k ℂ ^ B.card) s t := by
  induction B using Finset.induction_on generalizing s with
  | empty => rw [eliminate_empty,card_empty,pow_zero]
  | @insert j B a ih =>
    rw [card_insert_of_notMem a] at h ⊢
    rw [eliminate_insert m a,shifted,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.add_apply,Matrix.smul_apply,ih s (by omega),no_shorter s t (by omega),
      smul_zero,zero_add,pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro u _
    by_cases v : gap s u = 1
    · have p := triangle s u t
      rw [ih u (by omega)]
    rw [step_at,if_neg v,zero_mul,zero_mul]

def others (k i : ℕ) := (range (k+1)).erase i

theorem eliminate_all (l : i ≤ k) :
    eliminate X k (others k i) = roots X (others k i) i • modes X k i := by
  rw [eliminate,mix,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le l))]
  intro j h n
  have z : roots X (others k i) j = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨n,h⟩) (sub_self _)
  rw [z,zero_smul]

theorem far_entry (m : 2*k ≤ Fintype.card X) (l : i ≤ k)
    {s t : State X k} (h : gap s t = k) :
    roots X (others k i) i * modes X k i s t = ((k.factorial ^ 2 : ℕ) : ℂ) := by
  have p : (others k i).card = k := by
    rw [others,card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le l)),card_range]; omega
  have e := outside m (others k i) s t (by omega)
  rwa [eliminate_all l,Matrix.smul_apply,smul_eq_mul,p,shortest s t h] at e

omit [DecidableEq X] in
theorem roots_sign (m : 2*k ≤ Fintype.card X) (l : i ≤ k)
    {B : Finset ℕ} (u : B ⊆ others k i) :
    ∃ a : ℕ, 0 < a ∧ roots X B i = (-1 : ℂ) ^ (B.filter (· < i)).card * a := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,Nat.zero_lt_one,by simp [roots]⟩
  | @insert j B n ih =>
    obtain ⟨a,p,e⟩ := ih fun _ h => u (mem_insert_of_mem h)
    obtain ⟨w,r⟩ := mem_erase.mp (u (mem_insert_self _ _))
    have b := mem_range.mp r
    have v : roots X (insert j B) i = (energy X j - energy X i) * roots X B i :=
      prod_insert n
    rw [v,e,filter_insert]
    rcases lt_or_gt_of_ne w with g|g
    · have t := increasing g (show 2*i ≤ Fintype.card X by omega)
      refine ⟨(freq (Fintype.card X) i - freq (Fintype.card X) j) * a,
        Nat.mul_pos (Nat.sub_pos_of_lt t) p,?_⟩
      rw [if_pos g,card_insert_of_notMem (fun h => n (mem_filter.mp h).1),pow_succ,
        Nat.cast_mul,Nat.cast_sub t.le,energy,energy]
      ring
    have t := increasing g (show 2*j ≤ Fintype.card X by omega)
    refine ⟨(freq (Fintype.card X) j - freq (Fintype.card X) i) * a,
      Nat.mul_pos (Nat.sub_pos_of_lt t) p,?_⟩
    rw [if_neg g.not_gt,Nat.cast_mul,Nat.cast_sub t.le,energy,energy]
    ring

omit [DecidableEq X] in
theorem root_orientation (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    ∃ a : ℕ, 0 < a ∧ roots X (others k i) i = (-1 : ℂ) ^ i * a := by
  have e : ((others k i).filter (· < i)) = range i := by
    ext x
    rw [others,mem_filter,mem_erase,mem_range,mem_range]
    omega
  have z := roots_sign m l (B := others k i) Subset.rfl
  rwa [e,card_range] at z

#print axioms eliminate_insert
#print axioms outside
#print axioms eliminate_all
#print axioms far_entry
#print axioms root_orientation

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
