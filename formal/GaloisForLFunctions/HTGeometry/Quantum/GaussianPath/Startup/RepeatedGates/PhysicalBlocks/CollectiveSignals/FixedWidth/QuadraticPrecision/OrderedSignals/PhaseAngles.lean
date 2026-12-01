import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.QuarterPhases
import GaloisForLFunctions.QuantumAlg.Util.Complex

/-! # Selecting local fourth roots and resolving a half turn -/

open Real
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section

def rootPhase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

private theorem root_add (x y : ℝ) : rootPhase (x+y)=rootPhase x*rootPhase y := by
  simp only [rootPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem root_sum (L : List ℝ) : (L.map rootPhase).prod=rootPhase L.sum := by
  induction L with
  | nil => simp [rootPhase]
  | cons a L ih => rw [List.map_cons,List.prod_cons,List.sum_cons,ih,root_add]

/-- Folding the phase of z² into its principal arc chooses a sign of z.
The resulting fourth-root angle is measured linearly by the original
involution defect. -/
theorem signed_fourth_root (z : ℂ) (hz : ‖z‖=1) :
    ∃ θ : ℝ, ((rootPhase θ)^4=z ∨ (rootPhase θ)^4= -z) ∧
      ‖z^2-1‖/8≤|θ| ∧ |θ|≤Real.pi/16*‖z^2-1‖ := by
  let φ := (z^2).arg
  have hp : rootPhase φ=z^2 := by
    have hnorm : ‖z^2‖=1 := (norm_pow z 2).trans (by rw [hz,one_pow])
    have h := Complex.norm_mul_exp_arg_mul_I (z^2)
    change ((‖z^2‖:ℝ):ℂ)*rootPhase φ=z^2 at h
    simpa only [hnorm,Complex.ofReal_one,one_mul] using h
  refine ⟨φ/8,?_,?_,?_⟩
  · have hs : ((rootPhase (φ/8))^4)^2=z^2 := by
      rw [←pow_mul,show 4*2=8 by decide]
      rw [rootPhase,←Complex.exp_nat_mul]
      have he : ((8:ℕ):ℂ)*(((φ/8:ℝ):ℂ)*Complex.I)=(φ:ℂ)*Complex.I := by push_cast; ring
      rw [he]
      exact hp
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hs
  · have h := norm_exp_mul_I_sub_one_le φ
    change ‖rootPhase φ-1‖≤_ at h
    rw [hp] at h
    rwa [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),div_le_div_iff_of_pos_right (by norm_num)]
  · have h := QuantumAlg.two_div_pi_mul_abs_le_norm_exp_ofReal_mul_I_sub_one (Complex.abs_arg_le_pi (z^2))
    change 2/π*|φ|≤‖rootPhase φ-1‖ at h
    rw [hp] at h
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    have hh := mul_le_mul_of_nonneg_left h pi_pos.le
    rw [←mul_assoc,show π*(2/π)=2 by field_simp] at hh
    linarith only [hh]

private theorem angle_loss (L : List ℝ) (δ : ℝ) (h : ∀ x∈L, |x|≤δ) :
    ((L.map rootPhase).map (fun z => ‖z-1‖^2)).sum≤δ*(L.map abs).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_exp_mul_I_sub_one_le x) 2
    have hb := mul_le_mul_of_nonneg_right (h x List.mem_cons_self) (abs_nonneg x)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change ‖rootPhase x-1‖^2+((L.map rootPhase).map (fun z => ‖z-1‖^2)).sum≤δ*(|x|+(L.map abs).sum)
    change ‖rootPhase x-1‖^2≤_ at hsq
    linarith only [hsq,hb,ht]

/-- A signed angle sum within δ of either half turn separates the two
Bernoulli means. The variance loss uses the sum of the absolute angles. -/
theorem half_turn_separation (L : List ℝ) (δ : ℝ) (h : ∀ x∈L, |x|≤δ)
    (hp : |L.sum-π|≤δ ∨ |L.sum-(-π)|≤δ) :
    let Z := L.map rootPhase
    2≤‖(Z.map (phaseReading (1/2))).prod-(Z.map (phaseReading (1/4))).prod‖+
      δ+(7/2)*δ*(L.map abs).sum := by
  intro Z
  have hn : ∀ z∈Z, ‖z‖=1 := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    simp [rootPhase]
  have hphase := phase_product_separation Z hn
  have hneg : rootPhase (-π)= -1 := by
    simp only [rootPhase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]
  have hclose : ‖rootPhase L.sum-(-1)‖≤δ := by
    rcases hp with hp|hp
    · exact (show ‖rootPhase L.sum-(-1)‖≤|L.sum-π| by
        simpa only [rootPhase,Complex.exp_pi_mul_I] using norm_exp_sub_exp_le L.sum π).trans hp
    · rw [←hneg]
      exact (norm_exp_sub_exp_le L.sum (-π)).trans hp
  have ht := norm_sub_le_norm_sub_add_norm_sub (-1:ℂ) (rootPhase L.sum) 1
  rw [norm_sub_rev (-1:ℂ) (rootPhase L.sum),show ‖(-1:ℂ)-1‖=2 by norm_num] at ht
  have hh : Z.prod=rootPhase L.sum := root_sum L
  rw [hh] at hphase
  have he := angle_loss L δ h
  change (Z.map (fun z => ‖z-1‖^2)).sum≤_ at he
  linarith only [ht,hclose,hphase,he]

#print axioms signed_fourth_root
#print axioms half_turn_separation
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
