import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.BlockReadings
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ReadingArcs
import GaloisForLFunctions.HTGeometry.StaticLocalLaboratoryComplexityGrowthLaw

/-! # One compressed label tests all but a controlled number of eigenphases -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {I J B L : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype B] [Nonempty B]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem eval_sum {A : Type*} (s : Finset A) (v : A → EuclideanSpace ℂ I) (i : I) :
    (∑ j∈s, v j) i=∑ j∈s, v j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj,sum_insert hj,PiLp.add_apply,ih]

/-- Quantized phases fitting an orbit date admit one label that places
each physical eigenphase in a prescribed arc except on at most qκD/δ²
coordinates. The arc centers use only the label and the two frames. -/
theorem almost_all_readings (e : J × B ≃ I) (W V : Mat I) (hW : W∈unitary _) (hV : V∈unitary _)
    (p : L → ℂ) (hp : ∀ l, ‖p l‖=1) (w : I → L) {κ : ℝ} (hbound : ∀ i j, ‖W i j‖^2≤κ)
    (z : I → ℂ) (hz : ∀ i, ‖z i‖=1) {ε δ : ℝ} (hδ : 0≤δ) (hr : ε^2+4*δ<2)
    (hfit : ‖diagonal z-W*diagonal (fun i => p (w i))*star V‖≤ε) :
    ∃ (f : J → B × L) (S : Finset I), (S.card:ℝ)*δ^2 ≤ (Fintype.card B:ℝ)*(κ*Fintype.card I) ∧
      ∀ i∉S, let y := sampledReading e W V p f i
        ‖z i-Complex.exp ((y.arg:ℂ)*Complex.I)‖^2≤ε^2+4*δ := by
  classical
  let U := W*diagonal (fun i => p (w i))*star V
  have hu : U∈unitary _ := mul_mem (mul_mem hW
    (StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ (fun i => hp (w i)))) (Unitary.star_mem hV)
  obtain ⟨f,hf⟩ := compress_layer e W V hV p hp w hbound
  let Y := sampledReading e W V p f
  have hd (i : I) : (∑ j, column W V (p (w j)) j) i=U i i :=
    (eval_sum univ _ i).trans (diagonal_reading W V (fun j => p (w j)) i).symm
  rw [EuclideanSpace.norm_sq_eq] at hf
  simp only [PiLp.sub_apply,hd] at hf
  let S := univ.filter fun i => δ<‖Y i-U i i‖
  refine ⟨f,S,?_,?_⟩
  · calc
      _ = ∑ _i∈S, δ^2 := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i∈S, ‖Y i-U i i‖^2 := sum_le_sum fun i hi => pow_le_pow_left₀ hδ (mem_filter.mp hi).2.le 2
      _ ≤ ∑ i, ‖Y i-U i i‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hf
  · intro i hi
    have hgood : ‖Y i-U i i‖≤δ := le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact unitary_reading_arc z hz U hu hfit hr i _ ((norm_sub_rev ..).le.trans hgood)

#print axioms almost_all_readings
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
