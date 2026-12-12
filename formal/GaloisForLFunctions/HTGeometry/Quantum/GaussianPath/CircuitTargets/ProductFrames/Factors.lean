import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Compression
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Rotations
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ProductFrames
import GaloisForLFunctions.HTGeometry.AllReplicaCollectivePauliCasimir
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Compressing a tensor product without paying for local phases

Removing the phase of each local trace removes just one overall
phase from the product. Lifting a site preserves multiplication
and adjoints, hence does not enlarge the displacement. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open SpanningDensity.ProductInputs DiagonalSynthesis
open private one_factor from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ProductFrames

variable {K : ℕ}

private def lift (i : Fin K) : Spin →⋆ₐ[ℂ] Reg K :=
  let f : Spin →ₐ[ℂ] Reg K := AlgHom.ofLinearMap (finiteSingleSiteMatrixLinear i)
    (finiteSingleSiteMatrix_one i) (by
      intro A B
      change finiteSingleSiteMatrix i (A*B) = finiteSingleSiteMatrix i A * finiteSingleSiteMatrix i B
      simp only [finiteSingleSiteMatrix,finiteLocalMatrix_mul]
      congr 1
      funext j
      split <;> simp)
  ⟨f,by
    intro A
    change finiteSingleSiteMatrix i (star A) = star (finiteSingleSiteMatrix i A)
    simp only [finiteSingleSiteMatrix,Matrix.star_eq_conjTranspose,finiteLocalMatrix_conjTranspose]
    congr 1
    funext j
    split <;> simp⟩

private theorem lift_unitary (i : Fin K) (U : Frame) : lift i U.val ∈ unitary (Reg K) := by
  rw [Matrix.mem_unitaryGroup_iff,←map_star,←map_mul,(Unitary.mem_iff.mp U.2).2,map_one]

private theorem lift_close (i : Fin K) (U : Frame) :
    ‖lift i U.val - 1‖ ≤ ‖U.val - 1‖ := by
  letI : CStarAlgebra Spin := {}
  letI : CStarAlgebra (Reg K) := {}
  rw [←map_one (lift i),←map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

private theorem lift_price (hk : 2 ≤ K) (i : Fin K) (U : Frame) (m : ℕ) :
    Realizes 1 ((lift i U.val)^m) := by
  letI : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨b,hb⟩ := exists_ne i
  rw [←map_pow]
  exact one_factor i b hb.symm ⟨U.val^m,pow_mem U.2 m⟩

def adjusted (U : Frame) : Frame := by
  let c := (center U)⁻¹
  refine ⟨c • U.val,?_⟩
  have hc : ‖c‖ = 1 := by rw [show c=(center U)⁻¹ from rfl,norm_inv,center_norm,inv_one]
  rw [Matrix.mem_unitaryGroup_iff,star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    (Unitary.mem_iff.mp U.2).2,Complex.star_def,Complex.mul_conj',hc,Complex.ofReal_one,one_pow,one_smul]

theorem adjusted_dist (U : Frame) :
    ‖(adjusted U).val - 1‖ = ‖U.val - center U • (1:Spin)‖ := by
  have hn := norm_ne_zero_iff.mp (by rw [center_norm]; norm_num : ‖center U‖ ≠ 0)
  rw [←one_mul ‖(adjusted U).val - 1‖,←center_norm U,←norm_smul,smul_sub]
  change ‖center U • ((center U)⁻¹ • U.val) - _‖ = _
  rw [smul_inv_smul₀ hn]

def mass {K : ℕ} (α : ℝ) (U : Fin K → Frame) : ℝ :=
  ∑ i, weight α ‖(U i).val - center (U i) • (1:Spin)‖

theorem adjusted_product (U : Fin K → Frame) :
    (basisUnitary U).val = (∏ i, center (U i)) • (basisUnitary (adjusted ∘ U)).val := by
  ext x y
  change (∏ i, (U i).val (x i) (y i)) =
    (∏ i, center (U i)) * ∏ i, (adjusted (U i)).val (x i) (y i)
  rw [←Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hn : center (U i) ≠ 0 := norm_ne_zero_iff.mp (by rw [center_norm]; norm_num)
  change _ = center (U i) * ((center (U i))⁻¹ * (U i).val (x i) (y i))
  rw [mul_inv_cancel_left₀ hn]

theorem compress_product (hk : 2 ≤ K) {α : ℝ} (hα : 0 < α) (U : Fin K → Frame) :
    Compresses α (basisUnitary (adjusted ∘ U)).val (mass α U) := by
  classical
  let B := adjusted ∘ U
  let M (S : Finset (Fin K)) := finiteLocalMatrix fun i => if i∈S then (B i).val else 1
  let w i := weight α ‖(U i).val - center (U i) • (1:Spin)‖
  have hs (i : Fin K) : Compresses α (lift i (B i).val) (w i) := by
    apply (Compresses.power hα (lift_unitary i (B i)) (lift_price hk i (B i))).mono
    apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right ((lift_close i (B i)).trans_eq (adjusted_dist (U i))) hα.le
  have h (S : Finset (Fin K)) : Compresses α (M S) (∑ i ∈ S, w i) := by
    induction S using Finset.induction_on with
    | empty => simpa [M,finiteLocalMatrix_one] using Compresses.one K α
    | insert a S ha ih =>
      have he : M (insert a S) = lift a (B a).val * M S := by
        change M (insert a S) = finiteSingleSiteMatrix a (B a).val * M S
        dsimp only [M,finiteSingleSiteMatrix]
        rw [finiteLocalMatrix_mul]
        congr 1
        funext i
        by_cases hi : i = a
        · subst i
          simp [ha]
        · simp [hi]
      rw [he,sum_insert ha]
      exact (hs a).mul ih
  simpa [M,B,basisUnitary,w,mass] using h univ

#print axioms adjusted_product
#print axioms compress_product

end
end GaloisForLFunctions.HTGeometry.ProductFrames
