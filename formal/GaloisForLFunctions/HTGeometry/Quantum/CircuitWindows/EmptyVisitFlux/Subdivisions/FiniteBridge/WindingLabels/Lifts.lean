import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Integer lifts of the closed winding-parity cells -/

open Set Real
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels

/-- Reducing to [-1,1] around the nearest even integer makes the cosine
sign test exactly the half-unit winding bound, including both endpoints. -/
private theorem even_lift (y : ℝ) (h : 0 ≤ cos (y*π)) :
    ∃ m : ℤ, |y-2*m| ≤ 1/2 := by
  let m := ⌊(y+1)/2⌋
  let r := y-2*(m:ℝ)
  have hlow : (m:ℝ) ≤ (y+1)/2 := Int.floor_le _
  have hupp : (y+1)/2 < (m:ℝ)+1 := Int.lt_floor_add_one _
  have hr : |r| ≤ 1 := abs_le.mpr ⟨by dsimp only [r]; linarith only [hlow],
    by dsimp only [r]; linarith only [hupp]⟩
  have hcos : 0 ≤ cos (|r| *π) := by
    rw [←abs_of_pos pi_pos,←abs_mul,Real.cos_abs,
      show r*π=y*π-(m:ℝ)*(2*π) by dsimp only [r]; ring,Real.cos_sub_int_mul_two_pi]
    exact h
  refine ⟨m,?_⟩
  change |r| ≤ 1/2
  by_contra! hbig
  have hlt := strictAntiOn_cos (a:=π/2) (b:=|r| *π)
    ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩
    ⟨mul_nonneg (abs_nonneg _) pi_pos.le,by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr pi_pos.le⟩
    (by linarith only [mul_lt_mul_of_pos_right hbig pi_pos])
  rw [cos_pi_div_two] at hlt
  exact hcos.not_gt hlt

/-- Absolute frequencies select nondecreasing winding coordinates. At a
half-integer two integer lifts have the requested distance, and the sign
selects the parity of the lift. -/
theorem lifts_of_mem {d : ℕ} (w : Fin d → ℝ) (x : Fin d → Bool) {t : ℝ}
    (ht : t ∈ cell w x) : ∃ n : Fin d → ℤ, ∀ j,
      |t*(|w j|/(2*π))-(n j:ℝ)| ≤ 1/2 ∧ (x j=true ↔ Odd (n j)) := by
  classical
  suffices ∀ j, ∃ n : ℤ, |t*(|w j|/(2*π))-(n:ℝ)| ≤ 1/2 ∧ (x j=true ↔ Odd n) by
    choose n hn using this
    exact ⟨n,hn⟩
  intro j
  let y := t*(|w j|/(2*π))
  have hy : y*π = t*|w j|/2 := by dsimp only [y]; field_simp [pi_ne_zero]
  have hc : cos (y*π) = cos (t*w j/2) := by
    rw [hy]
    rcases le_total 0 (w j) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,neg_div,cos_neg]
  have hs := ht j
  cases hx : x j with
  | false =>
    simp only [hx,Bool.false_eq_true,if_false,one_mul] at hs
    obtain ⟨m,hm⟩ := even_lift y (hc.symm ▸ hs)
    refine ⟨2*m,?_,?_⟩
    · simpa only [Int.cast_mul,Int.cast_ofNat] using hm
    · simp [Int.odd_iff]
  | true =>
    simp only [hx,if_true,neg_one_mul] at hs
    have hmcos : 0 ≤ cos ((y-1)*π) := by
      rw [sub_mul,one_mul,cos_sub_pi,hc]; exact hs
    obtain ⟨m,hm⟩ := even_lift (y-1) hmcos
    refine ⟨2*m+1,?_,?_⟩
    · push_cast
      simpa only [show y-1-2*(m:ℝ)=y-(2*m+1) by ring] using hm
    · exact ⟨fun _ => ⟨m,rfl⟩,fun _ => rfl⟩

#print axioms lifts_of_mem
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
