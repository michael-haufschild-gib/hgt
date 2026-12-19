import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.TwoSidedCone.SiteAverage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadFloor.FrontierWord
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.SpinRelations

/-!
# A unitary is fixed up to a phase by its images of the single-site Pauli matrices

If two unitaries V, V' on K qubits carry every single-site Pauli matrix to
operators within δ of each other, then W = V'* V moves every single-site Pauli
matrix by at most δ under commutation. Averaging W over the sites one at a time
moves it by at most δ per site and ends at an operator commuting with every
Pauli matrix, a scalar. So W is within Kδ of a scalar, within 2Kδ of a unit
scalar z, and ‖V - z V'‖ ≤ 2Kδ.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadPlateau
open UntouchedSites TwoSidedCone
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance instCStarRegImage (K : ℕ) : CStarAlgebra (Reg K) where

variable {K : ℕ}

/-- Conjugating by a Pauli matrix moves an operator by its commutator with it. -/
theorem norm_conj_spin_sub (v : Fin K) (a : Fin 3) (X : Reg K) :
    ‖spin v a*X*spin v a-X‖ = ‖X*spin v a-spin v a*X‖ := by
  have e : spin v a*X*spin v a-X = spin v a*(X*spin v a-spin v a*X) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc (spin v a) (spin v a), spin_sq, one_mul]
  rw [e, CStarRing.norm_mem_unitary_mul _ (spin_mem_unitary v a)]

/-- The site average as the mean of the four conjugates by 1, σ², σ⁰ and σ⁰σ². -/
theorem siteAverage_eq_four (v : Fin K) (X : Reg K) :
    siteAverage v X = (1/4:ℂ) • (X+spin v 2*X*spin v 2+spin v 0*X*spin v 0+
      spin v 0*(spin v 2*X*spin v 2)*spin v 0) := by
  rw [siteAverage_apply, siteDephase_apply, siteDephase_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  module

/-- The site average moves X by at most its commutators with σ⁰ and σ² of the site. -/
theorem norm_siteAverage_sub_le (v : Fin K) {X : Reg K} {δ : ℝ}
    (h0 : ‖X*spin v 0-spin v 0*X‖ ≤ δ) (h2 : ‖X*spin v 2-spin v 2*X‖ ≤ δ) :
    ‖siteAverage v X-X‖ ≤ δ := by
  have e : siteAverage v X-X = (1/4:ℂ) • ((spin v 2*X*spin v 2-X)+(2:ℂ) • (spin v 0*X*spin v 0-X)+
      spin v 0*(spin v 2*X*spin v 2-X)*spin v 0) := by
    rw [siteAverage_eq_four]
    simp only [mul_sub, sub_mul]
    module
  have hA : ‖spin v 2*X*spin v 2-X‖ ≤ δ := (norm_conj_spin_sub v 2 X).trans_le h2
  have hB : ‖spin v 0*X*spin v 0-X‖ ≤ δ := (norm_conj_spin_sub v 0 X).trans_le h0
  have hC : ‖spin v 0*(spin v 2*X*spin v 2-X)*spin v 0‖ ≤ δ := by
    rw [CStarRing.norm_mul_mem_unitary _ (spin_mem_unitary v 0),
      CStarRing.norm_mem_unitary_mul _ (spin_mem_unitary v 0)]
    exact hA
  rw [e, norm_smul]
  have hn : ‖(1/4:ℂ)‖ = 1/4 := by norm_num
  have hn2 : ‖(2:ℂ) • (spin v 0*X*spin v 0-X)‖ ≤ 2*δ := by
    rw [norm_smul]
    have : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [this]
    linarith only [hB]
  have htri := norm_add₃_le (a := spin v 2*X*spin v 2-X) (b := (2:ℂ) • (spin v 0*X*spin v 0-X))
    (c := spin v 0*(spin v 2*X*spin v 2-X)*spin v 0)
  rw [hn]
  nlinarith only [htri, hA, hn2, hC]

private theorem siteDephase_mul_right {v : Fin K} {a : Fin 3} {W : Reg K} (h : Commute W (spin v a))
    (Y : Reg K) : siteDephase v a (Y*W) = siteDephase v a Y*W := by
  have e : spin v a*(Y*W)*spin v a = spin v a*Y*spin v a*W := by
    calc spin v a*(Y*W)*spin v a = spin v a*Y*(W*spin v a) := by simp only [mul_assoc]
      _ = spin v a*Y*(spin v a*W) := by rw [h.eq]
      _ = spin v a*Y*spin v a*W := by simp only [mul_assoc]
  rw [siteDephase_apply, siteDephase_apply, e, Matrix.smul_mul, add_mul]

/-- The site average at v commutes with the commutator with a Pauli matrix of another site. -/
theorem siteAverage_comm {v w : Fin K} (hw : w ≠ v) (X : Reg K) (b : Fin 3) :
    siteAverage v X*spin w b-spin w b*siteAverage v X =
      siteAverage v (X*spin w b-spin w b*X) := by
  have h0 : Commute (spin w b) (spin v 0) := spin_comm hw b 0
  have h2 : Commute (spin w b) (spin v 2) := spin_comm hw b 2
  simp only [map_sub, siteAverage_apply]
  rw [siteDephase_mul_right h2, siteDephase_mul_right h0, siteDephase_mul_left h2,
    siteDephase_mul_left h0]

/-- Averages of W over the sites 0, …, j-1, one at a time. -/
def avgSeq (W : Reg K) : ℕ → Reg K
  | 0 => W
  | j+1 => if h : j < K then siteAverage ⟨j,h⟩ (avgSeq W j) else avgSeq W j

theorem avgSeq_comm_le (W : Reg K) {δ : ℝ} (hW : ∀ v a, ‖W*spin v a-spin v a*W‖ ≤ δ) :
    ∀ (j : ℕ) (w : Fin K), j ≤ w.val → ∀ a, ‖avgSeq W j*spin w a-spin w a*avgSeq W j‖ ≤ δ
  | 0, w, _, a => hW w a
  | j+1, w, hj, a => by
    have ih := avgSeq_comm_le W hW j w (by omega) a
    dsimp only [avgSeq]
    split_ifs with h
    · have hne : w ≠ ⟨j,h⟩ := fun e => by
        rw [e] at hj
        exact absurd hj (by simp)
      rw [siteAverage_comm hne]
      exact (norm_siteAverage_le _ _).trans ih
    · exact ih

theorem avgSeq_dist (W : Reg K) {δ : ℝ} (hδ : 0 ≤ δ) (hW : ∀ v a, ‖W*spin v a-spin v a*W‖ ≤ δ) :
    ∀ j : ℕ, ‖avgSeq W j-W‖ ≤ j*δ
  | 0 => by simp [avgSeq]
  | j+1 => by
    have ih := avgSeq_dist W hδ hW j
    dsimp only [avgSeq]
    split_ifs with h
    · have hc := avgSeq_comm_le W hW j ⟨j,h⟩ le_rfl
      have h1 := norm_siteAverage_sub_le ⟨j,h⟩ (hc 0) (hc 2)
      calc ‖siteAverage ⟨j,h⟩ (avgSeq W j)-W‖
          ≤ ‖siteAverage ⟨j,h⟩ (avgSeq W j)-avgSeq W j‖+‖avgSeq W j-W‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ+j*δ := add_le_add h1 ih
        _ = ((j+1:ℕ):ℝ)*δ := by push_cast; ring
    · calc ‖avgSeq W j-W‖ ≤ j*δ := ih
        _ ≤ ((j+1:ℕ):ℝ)*δ := by push_cast; nlinarith only [hδ]

theorem avgSeq_commute (W : Reg K) :
    ∀ (j : ℕ) (w : Fin K), w.val < j → ∀ a, Commute (avgSeq W j) (spin w a)
  | 0, _, hw, _ => absurd hw (Nat.not_lt_zero _)
  | j+1, w, hw, a => by
    dsimp only [avgSeq]
    split_ifs with h
    · by_cases e : w = ⟨j,h⟩
      · subst e
        exact commute_siteAverage_spin _ _ a
      · have hlt : w.val < j := by
          have : w.val ≠ j := fun h' => e (Fin.ext h')
          omega
        exact commute_siteAverage_of_ne e (avgSeq_commute W j w hlt a)
    · exact avgSeq_commute W j w (by have := w.isLt; omega) a

/-- An operator moving every single-site Pauli matrix by at most δ is within Kδ of a scalar. -/
theorem near_scalar (W : Reg K) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ v a, ‖W*spin v a-spin v a*W‖ ≤ δ) : ∃ c : ℂ, ‖W-c • (1:Reg K)‖ ≤ K*δ := by
  obtain ⟨A,hA⟩ : ∃ A, A = avgSeq W K := ⟨_,rfl⟩
  have hs := scalar_of_all_sites (S := Fin K) (U := A) (fun _ => false)
    (fun v a => hA ▸ avgSeq_commute W K v v.isLt a)
  have hd : ‖A-W‖ ≤ K*δ := hA ▸ avgSeq_dist W hδ hW K
  have hs' : A (fun _ => false) (fun _ => false) • (1:Reg K) = A := hs.symm
  refine ⟨A (fun _ => false) (fun _ => false),?_⟩
  rw [hs', norm_sub_rev]
  exact hd

/-- A unitary within e of a scalar is within 2e of a unit scalar. -/
theorem near_unit_scalar {W : Reg K} (hW : W ∈ unitary (Reg K)) {c : ℂ} {e : ℝ}
    (h : ‖W-c • (1:Reg K)‖ ≤ e) : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖W-z • (1:Reg K)‖ ≤ 2*e := by
  have hW1 : ‖W‖ = 1 := CStarRing.norm_of_mem_unitary hW
  have h1 : ‖(1:Reg K)‖ = 1 := norm_one
  have hc : ‖c • (1:Reg K)‖ = ‖c‖ := by rw [norm_smul, h1, mul_one]
  have hce : |‖c‖-1| ≤ e := by
    rw [← hc, ← hW1, abs_sub_comm]
    exact (abs_norm_sub_norm_le W (c • 1)).trans h
  by_cases h0 : c = 0
  · refine ⟨1,norm_one,?_⟩
    rw [h0, zero_smul, sub_zero, hW1] at h
    calc ‖W-(1:ℂ) • (1:Reg K)‖ ≤ ‖W‖+‖(1:ℂ) • (1:Reg K)‖ := norm_sub_le _ _
      _ = 2 := by rw [hW1, one_smul, h1]; norm_num
      _ ≤ 2*e := by linarith only [h]
  · have hn0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hn : (‖c‖:ℂ) ≠ 0 := by exact_mod_cast hn0
    have hz : ‖c/(‖c‖:ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hn0]
    refine ⟨c/(‖c‖:ℂ),hz,?_⟩
    have hcz : c = (‖c‖:ℂ)*(c/(‖c‖:ℂ)) := by field_simp
    have hsub : c-c/(‖c‖:ℂ) = ((‖c‖-1:ℝ):ℂ)*(c/(‖c‖:ℂ)) := by
      push_cast
      rw [sub_mul, one_mul, ← hcz]
    have hdiff : ‖(c-c/(‖c‖:ℂ)) • (1:Reg K)‖ ≤ e := by
      rw [norm_smul, h1, mul_one, hsub, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hce
    calc ‖W-(c/(‖c‖:ℂ)) • (1:Reg K)‖
        ≤ ‖W-c • (1:Reg K)‖+‖c • (1:Reg K)-(c/(‖c‖:ℂ)) • (1:Reg K)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e+e := by
          rw [← sub_smul]
          exact add_le_add h hdiff
      _ = 2*e := by ring

/-- **Reconstruction.** Unitaries whose images of all single-site Pauli matrices are
within δ of each other agree up to a phase within 2Kδ. -/
theorem reconstruct {V V' : Reg K} (hV : V ∈ unitary (Reg K)) (hV' : V' ∈ unitary (Reg K))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ v a, ‖V*spin v a*star V-V'*spin v a*star V'‖ ≤ δ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖V-z • V'‖ ≤ 2*(K*δ) := by
  obtain ⟨W,hWdef⟩ : ∃ W, W = star V'*V := ⟨_,rfl⟩
  have hWu : W ∈ unitary (Reg K) := hWdef ▸ mul_mem (Unitary.star_mem hV') hV
  have h1 : V'*star V' = 1 := (Unitary.mem_iff.mp hV').2
  have h2 : V*star V = 1 := (Unitary.mem_iff.mp hV).2
  have hWc : ∀ v a, ‖W*spin v a-spin v a*W‖ ≤ δ := by
    intro v a
    have e : V'*(W*spin v a-spin v a*W)*star V = V*spin v a*star V-V'*spin v a*star V' := by
      rw [hWdef]
      simp only [mul_sub, sub_mul, ← mul_assoc]
      rw [h1, one_mul, mul_assoc (V'*spin v a*star V') V (star V), h2, mul_one]
    have hn : ‖V'*(W*spin v a-spin v a*W)*star V‖ = ‖W*spin v a-spin v a*W‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV), CStarRing.norm_mem_unitary_mul _ hV']
    rw [← hn, e]
    exact h v a
  obtain ⟨c,hc⟩ := near_scalar W hδ hWc
  obtain ⟨z,hz,hzW⟩ := near_unit_scalar hWu hc
  refine ⟨z,hz,?_⟩
  have e : V-z • V' = V'*(W-z • (1:Reg K)) := by
    rw [mul_sub, mul_smul_comm, mul_one, hWdef, ← mul_assoc, (Unitary.mem_iff.mp hV').2, one_mul]
  rw [e, CStarRing.norm_mem_unitary_mul _ hV']
  exact hzW

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadPlateau
