import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Turn

/-! # A sweep of all retained rotations

The full product follows the sum of its infinitesimal generators to
second order in weighted norm. The physical circuit omits the long
words and stays close to the product in operator norm. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open DiagonalSynthesis
variable {K : ℕ} {r : ℝ}

/-- Operator errors add under products of unitaries. -/
theorem product_error {X Y W V : Reg K} (hY : Y ∈ unitary (Reg K))
    (hW : W ∈ unitary (Reg K)) :
    ‖X*Y-W*V‖ ≤ ‖X-W‖+‖Y-V‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (W*Y) _).trans_eq
  rw [←Matrix.sub_mul,←Matrix.mul_sub,CStarRing.norm_mul_mem_unitary _ hY,
    CStarRing.norm_mem_unitary_mul _ hW]

private theorem error_sum (hr : 1 ≤ r) (X Y A B : Reg K) {x y : ℝ}
    (hX : mass r (X-1) ≤ 2*x) (hY : mass r (Y-1) ≤ 2*y)
    (ha : mass r (X-1-A) ≤ 2*x^2) (hb : mass r (Y-1-B) ≤ 2*y^2) :
    mass r (X*Y-1-(A+B)) ≤ 2*(x+y)^2 := by
  have hc : mass r ((X-1)*(Y-1)) ≤ 2*x*(2*y) :=
    (mass_mul hr ..).trans (mul_le_mul hX hY (mass_nonneg hr _) ((mass_nonneg hr _).trans hX))
  rw [show X*Y-1-(A+B) = (X-1-A)+(Y-1-B)+(X-1)*(Y-1) by noncomm_ring]
  apply (mass_add hr ..).trans
  apply (add_le_add ((mass_add hr ..).trans (add_le_add ha hb)) hc).trans_eq
  ring

theorem sweep (hk : 2 ≤ K) (hr : 1 ≤ r) (L : ℕ) (a : Label K → ℝ) (S : Finset (Label K))
    (h : ∑ P ∈ S, fee r P (a P) ≤ 1/2) :
    ∃ Y W : Reg K, Y ∈ unitary (Reg K) ∧ W ∈ unitary (Reg K) ∧
      Realizes (∑ P ∈ S, price L P) W ∧
      ‖Y-W‖ * r^L ≤ 2*(∑ P ∈ S, fee r P (a P)) ∧
      mass r (Y-1-∑ P ∈ S, linear P (a P)) ≤ 2*(∑ P ∈ S, fee r P (a P))^2 := by
  classical
  let c (P) := fee r P (a P)
  let g (P) := linear P (a P)
  have hp := zero_lt_one.trans_le hr
  have hc (P) : 0 ≤ c P := by unfold c fee; positivity
  have hg (J : Finset (Label K)) : mass r (∑ P ∈ J, g P) ≤ ∑ P ∈ J, c P := by
    apply (mass_sum hr ..).trans_eq
    exact sum_congr rfl fun P _ => linear_mass ..
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,1,one_mem _,one_mem _,by simpa using Realizes.one K,
      by simp,by simp [mass_zero]⟩
  | insert p S hps ih =>
    change ∑ P ∈ insert p S, c P ≤ 1/2 at h
    rw [sum_insert hps] at h
    have hc₀ : 0 ≤ ∑ P ∈ S, c P := sum_nonneg fun i _ => hc i
    have h₁ := (le_add_of_nonneg_right hc₀).trans h
    have h₂ := (le_add_of_nonneg_left (hc p)).trans h
    obtain ⟨Y,W,hy,hw,hW,he,hY⟩ := ih h₂
    obtain ⟨V,hv,hV,herr⟩ := trim_turn hk hr p (a p) h₁ L
    have hy' : mass r (Y-1) ≤ 2*(∑ P ∈ S, c P) := by
      have ha := mass_add hr (Y-1-∑ P ∈ S, g P) (∑ P ∈ S, g P)
      rw [sub_add_cancel] at ha
      apply (ha.trans (add_le_add hY (hg S))).trans
      change 2*(∑ P ∈ S, c P)^2 + _ ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right h₂ hc₀]
    refine ⟨turn p (a p)*Y,V*W,mul_mem (turn_unitary ..) hy,mul_mem hv hw,?_,?_,?_⟩
    · rw [sum_insert hps]
      exact hV.mul hW
    · rw [sum_insert hps,mul_add]
      apply (mul_le_mul_of_nonneg_right (product_error hy hv) (by positivity : 0 ≤ r^L)).trans
      rw [add_mul]
      exact add_le_add herr he
    · rw [sum_insert hps,sum_insert hps]
      exact error_sum hr _ _ _ _ (turn_size hr p _ h₁) hy' (turn_error hr p _ h₁) hY

#print axioms sweep

end
end GaloisForLFunctions.HTGeometry.PauliAction
