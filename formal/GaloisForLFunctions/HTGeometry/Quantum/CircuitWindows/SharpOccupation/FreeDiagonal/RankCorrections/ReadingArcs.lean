import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.Columns
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.AlmostAllArcs

/-! # Phase arcs after correcting arbitrary singular directions -/

open Matrix Complex Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
open private eval_sum from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.AlmostAllArcs
noncomputable section
variable {I J B L : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype B] [Nonempty B]
private abbrev Mat (I : Type*) := Matrix I I ℂ

omit [Nonempty I] in
/-- The squared error in a single input eigenvector is the real overlap defect. -/
private theorem column_overlap (z : I→ℂ) (hz : ∀ i, ‖z i‖=1) (U : Mat I) (hu : U∈unitary _) (i : I) :
    2-2*(z i*conj (U i i)).re=‖colVec (diagonal z-U) i‖^2 := by
  let A := diagonal z
  have hA := (Unitary.mem_iff.mp (StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general z hz)).1
  have hg : star (A-U)*(A-U)=1+1-star A*U-star U*A := by
    rw [star_sub,sub_mul,mul_sub,mul_sub,hA,(Unitary.mem_iff.mp hu).1]
    abel
  rw [col_re]
  change _=((star (A-U)*(A-U)) i i).re
  rw [hg]
  simp [A,Matrix.star_eq_conjTranspose,Complex.mul_re]
  ring

/-- The phase labels come from the same column compression as in the full
operator norm fit. Discarded singular directions add only their own
exceptional coordinates, without enlarging the family of labels. -/
theorem corrected_readings (e : J×B≃I) (W V : Mat I) (hW : W∈unitary _) (hV : V∈unitary _)
    (p : L→ℂ) (hp : ∀ l, ‖p l‖=1) (w : I→L) {κ : ℝ} (hb : ∀ i j, ‖W i j‖^2≤κ)
    (z : I→ℂ) (hz : ∀ i, ‖z i‖=1) (R : Mat I) {ε δ γ : ℝ}
    (hδ : 0<δ) (hγ : 0<γ) (hr : (ε+γ)^2+4*δ<2)
    (hf : ‖diagonal z-W*diagonal (fun i => p (w i))*star V-R‖≤ε) :
    ∃ (f : J→B×L) (S T : Finset I),
      (S.card:ℝ)*δ^2≤(Fintype.card B:ℝ)*(κ*Fintype.card I) ∧
      (T.card:ℝ)*γ^2≤(R.rank:ℝ)*‖R‖^2 ∧
      ∀ i∉S∪T, let y := sampledReading e W V p f i
        ‖z i-Complex.exp ((y.arg:ℂ)*Complex.I)‖^2≤(ε+γ)^2+4*δ := by
  classical
  let U := W*diagonal (fun i => p (w i))*star V
  have hu : U∈unitary _ := mul_mem (mul_mem hW
    (StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ (fun i => hp (w i)))) (Unitary.star_mem hV)
  obtain ⟨T,hT,hcol⟩ := trimmed_column_fit (diagonal z) U R hγ.le hf
  obtain ⟨f,hf'⟩ := compress_layer e W V hV p hp w hb
  let Y := sampledReading e W V p f
  have hd (i : I) : (∑ j, column W V (p (w j)) j) i=U i i :=
    (eval_sum univ _ i).trans (diagonal_reading W V (fun j => p (w j)) i).symm
  rw [EuclideanSpace.norm_sq_eq] at hf'
  simp only [PiLp.sub_apply,hd] at hf'
  let S := univ.filter fun i => δ<‖Y i-U i i‖
  refine ⟨f,S,T,?_,hT,?_⟩
  · calc (S.card:ℝ)*δ^2 = ∑ _i∈S, δ^2 := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ ∑ i∈S, ‖Y i-U i i‖^2 := sum_le_sum fun _ hi => pow_le_pow_left₀ hδ.le (mem_filter.mp hi).2.le _
         _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hf'
  · intro i hi
    have hgood : ‖Y i-U i i‖≤δ := le_of_not_gt fun h => hi (mem_union_left T (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hc := (column_overlap z hz U hu i).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hcol i (fun h => hi (mem_union_right S h))) 2)
    exact reading_arc (hz i) ((norm_entry_le_l2_opNorm U i i).trans_eq (CStarRing.norm_of_mem_unitary hu))
      hc ((norm_sub_rev ..).le.trans hgood) hr

#print axioms corrected_readings
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
