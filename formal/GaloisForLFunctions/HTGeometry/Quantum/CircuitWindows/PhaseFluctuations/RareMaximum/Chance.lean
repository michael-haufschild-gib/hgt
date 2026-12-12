import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Hard
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Mean

/-! # Small compression of typical diagonal phases -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
open SharpOccupation.UnitaryBalls
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

variable {K : ℕ}

/-- The phases on one selected block are independent Haar coordinates. -/
def onBlock (q : Form K) (j : Group K) :
    UnitAddTorus (Lab K) →+ UnitAddTorus (Fin (width K)) where
  toFun z b := z (q.symm (j,b))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem onBlock_law (q : Form K) (j : Group K) :
    MeasurePreserving (onBlock q j) volume volume := by
  letI : (volume : Measure (UnitAddTorus (Lab K))).IsAddHaarMeasure := {}
  letI : (volume : Measure (UnitAddTorus (Fin (width K)))).IsAddHaarMeasure := {}
  apply (onBlock q j).measurePreserving (continuous_pi fun _ => continuous_apply _)
  · intro z
    refine ⟨fun i => z (q i).2,?_⟩
    funext b
    change z (q (q.symm (j,b))).2 = z b
    rw [Equiv.apply_symm_apply]
  · simp only [measure_univ]

theorem packet_contraction (z : UnitAddTorus (Lab K)) : ‖packet z‖ ≤ 1 := by
  rw [packet,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (Circle.norm_coe _).le

private theorem good_blocks (q : Form K) (z : UnitAddTorus (Lab K))
    (h : ∀ j : Group K, ‖phaseSum (onBlock q j z)‖ ≤ (width K:ℝ)/32) :
    ‖(flat q)ᴴ*packet z*flat q‖ ≤ 1/32 := by
  have hb : 0 < width K := by unfold width; positivity
  rw [packet,flat_diagonal,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  change ‖(width K:ℂ)⁻¹*phaseSum (onBlock q j z)‖ ≤ _
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact (h j).trans_eq (by ring)

private theorem block_cost (hK : 128 ≤ K) :
    (Fintype.card (Group K):ℝ) * (4*Real.exp (-(width K:ℝ)/8192)) ≤ 1/(2:ℝ)^K := by
  have hn : Fintype.card (Group K) ≤ 2^K := by
    rw [←flat_dimension hK,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by unfold width; positivity)
  have hb : (2:ℝ)^(4*K) ≤ Real.exp ((width K:ℝ)/8192) := by
    apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (4*K)).trans
    rw [←Real.exp_nat_mul,mul_one,Real.exp_le_exp,le_div_iff₀ (by norm_num)]
    have h : 32768*(K:ℝ) ≤ width K := by exact_mod_cast width_lower K
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_le_div_iff₀
    (Real.exp_pos _) (by positivity),one_mul]
  apply le_trans _ hb
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (Fintype.card (Group K):ℝ) ≤ 2^K by exact_mod_cast hn) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity)).trans
  rw [show (4:ℝ)=2^2 by norm_num,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The whole exceptional set of large compressions has probability at
most one inverse Hilbert dimension. -/
theorem compression_tail (hK : 128 ≤ K) (q : Form K) :
    volume.real {z : UnitAddTorus (Lab K) | 1/32 < ‖(flat q)ᴴ*packet z*flat q‖} ≤ 1/(2:ℝ)^K := by
  let A := {y : UnitAddTorus (Fin (width K)) | (width K:ℝ)/32 < ‖phaseSum y‖}
  have ha : MeasurableSet A := isOpen_lt continuous_const (phaseSum_continuous _).norm |>.measurableSet
  let F (j : Group K) := onBlock q j ⁻¹' A
  have hm (j : Group K) : volume.real (F j) ≤ 4*Real.exp (-(width K:ℝ)/8192) :=
    ((onBlock_law q j).measureReal_preimage ha.nullMeasurableSet).trans_le
      (block_tail (by unfold width; positivity))
  have hsub : {z : UnitAddTorus (Lab K) | 1/32 < ‖(flat q)ᴴ*packet z*flat q‖} ⊆ ⋃ j, F j := by
    intro z hz
    by_contra hn
    exact (good_blocks q z fun j => le_of_not_gt fun h => hn (mem_iUnion.mpr ⟨j,h⟩)).not_gt hz
  apply (measureReal_mono (μ:=volume) hsub (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le F).trans _)
  apply (Finset.sum_le_sum fun i _ => hm i).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact block_cost hK

#print axioms compression_tail
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
