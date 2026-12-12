import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Logarithm
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Controls
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SizeCertificate

/-! # Action of a gate on an arbitrary pair of sites

A commuting principal logarithm has at most sixteen nonzero Pauli
coordinates, all of weight at most two. The price of the gate is
bounded by a constant times its chord from the identity. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open Real UntouchedSites UntouchedSites.LocalReturns UntouchedSites.ErrorLaw
open private twoQubitLift_supported from GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitDeletionBound
variable {K : ℕ} {r : ℝ}

private theorem coefficient_bound (H : Reg K) (P : Label K) : ‖pauliCoeff H P‖ ≤ ‖H‖ := by
  have hh := le_opNorm_pauliCombination (pauliCoeff H)
  rw [sum_pauliCoeff_smul] at hh
  apply le_trans _ hh
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f:=fun Q => ‖pauliCoeff H Q‖^2) (fun _ _ => sq_nonneg _) (mem_univ P)

/-- Letters outside S have zero coefficients, including for a dense
logarithm obtained by diagonalizing the entire register. -/
theorem supported_mass (hr : 1 ≤ r) (H : Reg K) (S : Finset (Fin K))
    (h : ∀ v ∉ S, ∀ a, Commute H (spin v a)) :
    mass r H ≤ (4:ℝ)^S.card * (‖H‖*r^S.card) := by
  classical
  let T := univ.filter fun P : Label K => labelSupport P ⊆ S
  have he : mass r H = ∑ P ∈ T, ‖pauliCoeff H P‖ * r^pauliWeight P := by
    symm
    apply sum_subset (subset_univ T)
    intro P _ hp
    obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp
      (show ¬labelSupport P ⊆ S from fun h' => hp (mem_filter.mpr ⟨mem_univ _,h'⟩))
    rw [pauliCoeff_eq_zero_of_commute (h v hv') (mem_labelSupport.mp hv),norm_zero,zero_mul]
  have hc : T.card ≤ 4^S.card := by
    let f (P : Label K) := fun i : ↥S => P i.val
    have hit : Set.InjOn f T := by
      intro P hp Q hq he
      funext i
      by_cases hi : i ∈ S
      · exact congrFun he ⟨i,hi⟩
      have h₀ (R : Label K) (hR : R ∈ T) : R i = none := by
        by_contra hne
        exact hi ((mem_filter.mp hR).2 (mem_labelSupport.mpr hne))
      rw [h₀ P hp,h₀ Q hq]
    apply (card_le_card_of_injOn f (t:=univ) (fun _ _ => mem_univ _) hit).trans_eq
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
  have hp := zero_lt_one.trans_le hr
  rw [he]
  have hd (P) (hh : P ∈ T) : ‖pauliCoeff H P‖ * r^pauliWeight P ≤ ‖H‖*r^S.card := by
    have hw : pauliWeight P ≤ S.card := card_le_card (mem_filter.mp hh).2
    exact mul_le_mul (coefficient_bound ..) (pow_le_pow_right₀ hr hw) (by positivity) (norm_nonneg _)
  apply (sum_le_sum hd).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem gate_drive (hr : 1 ≤ r) (a b : Fin K) (hab : a ≠ b)
    (G : specialUnitaryGroup (Bool × Bool) ℂ) :
    let U := twoQubitLift a b hab G
    ∃ c : ℝ, Drive r U.val c ∧ c ≤ 8*π*‖U.val-1‖*r^2 := by
  intro U
  obtain ⟨H,hU,hd,hcomm⟩ := principal U
  let S : Finset (Fin K) := {a,b}
  have hm (v) (hv : v ∉ S) (i) : Commute H.val (spin v i) := by
    apply hcomm
    have hP : IsSiteSupported {v} (spin v i) :=
      finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun w hw =>
        (show siteLabel v i w = none from if_neg (by simpa only [mem_singleton] using hw))
    exact (commute_of_isSiteSupported_disjoint (Finset.disjoint_singleton_left.mpr hv)
      hP (twoQubitLift_supported a b hab G)).symm
  have h := supported_mass hr H.val S hm
  rw [show S.card = 2 by simp [S,hab]] at h
  refine ⟨|(-1:ℝ)| * mass r H.val,?_,?_⟩
  · rw [←hU]
    exact Drive.pulse H _
  rw [abs_neg,abs_one,one_mul]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (sq_nonneg r))
    (by norm_num : 0 ≤ (4:ℝ)^2)).trans_eq
  ring

#print axioms supported_mass
#print axioms gate_drive

end
end GaloisForLFunctions.HTGeometry.PauliAction
