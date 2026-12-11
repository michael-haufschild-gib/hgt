import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Capacity

/-! # A large forest with uniformly small winding residuals -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
noncomputable section

/-- If the total lifted error is at most a twentieth of a turn, at least
four fifths of the edges have residual at most 1/(4m). All these edges
can use the same transverse lattice scale. -/
theorem four_fifths_small {m : ℕ} (hm : 0 < m) (d : Fin m→ℝ) (hd : ∀ i, 0≤d i)
    (hs : ∑ i,d i ≤ 1/20) :
    let S := univ.filter fun i => 4*(m:ℝ)*d i ≤ 1
    4*m ≤ 5*S.card ∧ ∀ i∈S, d i ≤ 1/(4*m) := by
  classical
  intro S
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hbad (i) (hi : i∈Sᶜ) : 1 ≤ 4*(m:ℝ)*d i := by
    have h : ¬4*(m:ℝ)*d i≤1 := by simpa only [S,mem_compl,mem_filter,mem_univ,true_and] using hi
    exact (lt_of_not_ge h).le
  have hcount : ((Sᶜ.card:ℕ):ℝ) ≤ 4*(m:ℝ)/20 := calc
    _ = ∑ _i∈Sᶜ,(1:ℝ) := by simp
    _ ≤ ∑ i∈Sᶜ,4*(m:ℝ)*d i := sum_le_sum hbad
    _ = 4*(m:ℝ)*∑ i∈Sᶜ,d i := (mul_sum ..).symm
    _ ≤ 4*(m:ℝ)*(1/20) := mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg (fun i => hd i)).trans hs) (by positivity)
    _ = _ := by ring
  have hbadCount : 5*Sᶜ.card ≤ m := by exact_mod_cast (show 5*(Sᶜ.card:ℝ)≤m by linarith only [hcount])
  have hcard : Sᶜ.card+S.card=m := by simpa only [Fintype.card_fin] using S.card_compl_add_card
  refine ⟨by omega,fun i hi => ?_⟩
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (d i)] using (mem_filter.mp hi).2)

#print axioms four_fifths_small
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.SubgroupRanks
