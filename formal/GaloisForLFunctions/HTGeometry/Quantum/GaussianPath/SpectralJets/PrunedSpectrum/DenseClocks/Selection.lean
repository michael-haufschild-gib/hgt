import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.DenseClocks.Differences
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! # Selecting dense cells with a common fine offset -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
noncomputable section

private theorem dense_cells {X Y : Type} (A : Finset X) (R : Finset Y)
    (hR : R.Nonempty) (w : X → Y → ℝ) {p q : ℝ} (hp : 0 ≤ p)
    (hw : ∀ x y, w x y ≤ q) (hq : 0 ≤ q)
    (h : A.card * (R.card * p) ≤ ∑ x ∈ A, ∑ y ∈ R, w x y) :
    ∃ r ∈ R, ∃ S ⊆ A, A.card*p ≤ 2*S.card*q ∧
      ∀ x ∈ S, 0 < w x r ∧ R.card*p ≤ 2*∑ y ∈ R, w x y := by
  classical
  let S (y : Y) := A.filter fun x => 0 < w x y ∧ R.card*p ≤ 2*∑ z ∈ R, w x z
  let f (x : X) (y : Y) := if x ∈ S y then q else 0
  have hf (x) (hx : x ∈ A) : ∑ y ∈ R, w x y ≤ R.card*p/2 + ∑ y ∈ R, f x y := by
    by_cases hh : R.card*p ≤ 2*∑ y ∈ R, w x y
    · apply le_add_of_nonneg_of_le (by positivity)
      refine sum_le_sum (fun y _ => ?_)
      by_cases he : 0 < w x y
      · rw [show f x y = q from if_pos (mem_filter.mpr ⟨hx,he,hh⟩)]
        exact hw _ _
      exact (le_of_not_gt he).trans (ite_nonneg hq le_rfl)
    · exact (show ∑ y ∈ R, w x y ≤ R.card*p/2 by linarith only [hh]).trans
        (le_add_of_nonneg_right (sum_nonneg (fun _ _ => ite_nonneg hq le_rfl)))
  have hs (y : Y) : ∑ x ∈ A, f x y = (S y).card*q := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset ..),sum_const,nsmul_eq_mul]
  have hh := h.trans (sum_le_sum hf)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm] at hh
  simp_rw [hs] at hh
  have hsum : ∑ _ ∈ R, A.card * p ≤ ∑ y ∈ R, 2*(S y).card*q := by
    simp only [sum_const,nsmul_eq_mul,mul_assoc,←mul_sum]
    linarith only [hh]
  obtain ⟨r,hr,hrr⟩ := exists_le_of_sum_le hR hsum
  exact ⟨r,hr,S r,filter_subset ..,hrr,fun _ hx => (mem_filter.mp hx).2⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def digits (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) : Finset (Word I) :=
  Fintype.piFinset fun _ => Finset.Ico 0 (k:ℤ)

theorem mem_digits {k : ℕ} {a : Word I} :
    a ∈ digits I k ↔ ∀ i, 0 ≤ a i ∧ a i < (k:ℤ) := by
  simp only [digits,Fintype.mem_piFinset,Finset.mem_Ico]

theorem card_digits (k : ℕ) : (digits I k).card = k^Fintype.card I := by
  simp only [digits,Fintype.card_piFinset,Int.card_Ico,sub_zero,Int.toNat_natCast,prod_const,card_univ]

theorem digits_width {k : ℕ} {s : Finset (Word I)} (h : s ⊆ digits I k) (i : I) :
    (s.image (· i)).card ≤ k := by
  apply (card_le_card (t := Finset.Ico (0:ℤ) k) ?_).trans_eq
  · rw [Int.card_Ico,sub_zero,Int.toNat_natCast]
  rintro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_Ico.mpr (mem_digits.mp (h ha) i)

abbrev Grid (I : Type) (L : ℕ) := I → ZMod L

def address {L : ℕ} (m : ℕ) (a r : Word I) : Grid I L :=
  fun i => ((m:ℤ)*a i + r i : ℤ)

/-- A single grid translation leaves many heavy cells with a common
occupied subcell. Only an upper bound on the mass of a subcell is used. -/
theorem select {L : ℕ} [NeZero L] (k m : ℕ) (hm : 0 < m)
    (w : Grid I L → ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hw : ∀ x, w x ≤ q) (h : (L:ℝ)^Fintype.card I * p ≤ ∑ x, w x) :
    ∃ z : Grid I L, ∃ r ∈ digits I m, ∃ s ⊆ digits I k,
      (k:ℝ)^Fintype.card I*p ≤ 2*s.card*q ∧ ∀ a ∈ s,
      0 < w (z+address (m+1) a r) ∧
      (m:ℝ)^Fintype.card I*p ≤ 2*∑ y ∈ digits I m, w (z+address (m+1) a y) := by
  let A := digits I k
  let R := digits I m
  let v (z : Grid I L) a r := w (z+address (m+1) a r)
  have ht (a r : Word I) : (L:ℝ)^Fintype.card I*p ≤ ∑ z, v z a r :=
    h.trans_eq (Equiv.sum_comp (Equiv.addRight _) w).symm
  have hsum : ∑ _z : Grid I L, A.card*(R.card*p) ≤
      ∑ z : Grid I L, ∑ a ∈ A, ∑ r ∈ R, v z a r := by
    have hh := sum_le_sum (s := A) (fun a _ => sum_le_sum (s := R) (fun r _ => ht a r))
    simp only [sum_const,nsmul_eq_mul] at hh
    rw [sum_comm (s := univ) (t := A)]
    simp_rw [sum_comm (s := univ) (t := R)]
    simp only [sum_const,card_univ,Fintype.card_fun,ZMod.card,Nat.cast_pow,nsmul_eq_mul]
    exact (le_of_eq (by ring)).trans hh
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty hsum
  have hR : R.Nonempty := card_pos.mp (by rw [show R = digits I m from rfl,card_digits]; positivity)
  obtain ⟨r,hr,s,hs,hsq,hsr⟩ := dense_cells A R hR (v z) hp (fun _ _ => hw _) hq hz
  simp only [A,R,card_digits,Nat.cast_pow] at hsq hsr
  exact ⟨z,r,hr,s,hs,hsq,hsr⟩

#print axioms select
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum.DenseClocks
