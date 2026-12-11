import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.NearDiagonal.BlockMergers.Physical.JoinHamiltonian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.NearDiagonal.LinearCap.Carrier
import GaloisForLFunctions.HTGeometry.PathCarrierSeparatingDirection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.AlignedBasis

/-! # The same bounded ternary carrier separates each physical child -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open _root_.Matrix Finset
open NearDiagonal.BlockMergers FirstAscent.ThermodynamicEdges
open scoped Matrix.Norms.L2Operator
open private place_block from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.NearDiagonal.BlockMergers.Physical.JoinHamiltonian

/-- Restoring the physical seam adds exactly its nine Pauli products. -/
theorem restore_edge (l r : ℕ) (x : PathLabel (l+r+2) → ℝ) :
    let u := (WithLp.toLp 2 x : PathShell (l+r+2))
    let a : Fin (l+r+2+1) := ⟨l+1,by omega⟩
    pathHamiltonian u = blockSum l r x+edgePart u a := by
  intro u a
  let term (i : PathLabel (l+r+2)) := ((x i:ℝ):ℂ) • finitePauliMatrix (pathWord i)
  rw [pathHamiltonian_eq_sum]
  change (∑ i, term i)=_
  rw [←(joinEquiv l r).sum_comp term,Fintype.sum_sum_type (fun i => term (joinEquiv l r i)),
    Fintype.sum_sum_type (fun i => term (joinEquiv l r (.inr i)))]
  change _=(Subregister.place _ (pathHamiltonian (WithLp.toLp 2 (fun i => x (translateLabel (B:=0) _ i)) : PathShell l))+
    Subregister.place _ (pathHamiltonian (WithLp.toLp 2 (fun i => x (translateLabel (B:=l+2) _ i)) : PathShell r)))+_
  rw [place_block,place_block]
  exact (add_assoc _ _ _).symm

theorem translated_carrier {m n k : ℕ} (h : k+(m+2) ≤ n+2) (A : ℝ) (i : PathLabel m) :
    sepCarrier n A 0 (translateLabel h i)=sepCarrier m (A*3^k) 0 i := by
  rcases i with ⟨j,s⟩ | ⟨j,p⟩
  · change (if s=2 then A*3^(k+j.val) else 0)=(if s=2 then A*3^k*3^j.val else 0)
    rw [pow_add,mul_assoc]
  · rfl

/-- The same cube controls each child independently of its offset. The fixed
base-three scale increases with the offset, so the first block gives the least gap. -/
theorem child_frame {n m k : ℕ} (h : k+(m+2) ≤ n+2) (x : PathLabel n → ℝ)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbox : ∀ i, |x i - sepCarrier n A 0 i| ≤ r)
    (hsmall : 2*((Fintype.card (PathLabel n):ℝ)*r) ≤ A) :
    let u := (WithLp.toLp 2 (fun i => x (translateLabel h i)) : PathShell m)
    ∃ (U : unitaryGroup (Fin (m+2) → Bool) ℂ) (a : (Fin (m+2) → Bool) → ℝ),
      pathHamiltonian u=U.val*diagonal (fun i => (a i:ℂ))*star U.val ∧
      ‖U.val-1‖ ≤ 4*Real.sqrt packConstant/(2*A)*((Fintype.card (PathLabel n):ℝ)*r+r) := by
  intro u
  let w := sepCarrier m (A*3^k) 0
  let M : ℝ := Fintype.card (PathLabel n)
  have hm : Fintype.card (PathLabel m) ≤ Fintype.card (PathLabel n) :=
    Fintype.card_le_of_injective _ (translateLabel_injective h)
  have hnorm := NearDiagonal.coordinate_norm_bound u w (fun i => (translated_carrier h A i) ▸ hbox (translateLabel h i))
  have hd : ‖pathHamiltonian u-diagonal (fun i => (pathDiagEnergy w i:ℂ))‖ < M*r+r := by
    rw [←pathHamiltonian_eq_diagonal w (sepCarrier_offDiag _ _)]
    have hle : (Fintype.card (PathLabel m):ℝ) ≤ M := by
      dsimp only [M]
      exact_mod_cast hm
    exact (hnorm.trans (mul_le_mul_of_nonneg_right hle hr.le)).trans_lt (lt_add_of_pos_right _ hr)
  have h₁ : 1 ≤ M := by
    have hn : 0 < Fintype.card (PathLabel n) := Fintype.card_pos
    dsimp only [M]
    exact_mod_cast (show 1 ≤ Fintype.card (PathLabel n) from hn)
  have hr' : r ≤ M*r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hr.le
  have hsep (i j) (hij : i ≠ j) : 2*A ≤ |pathDiagEnergy w i-pathDiagEnergy w j| := by
    have h := abs_sub_pathDiagEnergy_sepCarrier_ge (n:=m) (A:=A*3^k) (b:=0) (by positivity) le_rfl hij
    simp only [mul_zero,zero_mul,sub_zero] at h
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA.le
      (one_le_pow₀ (by norm_num) : 1 ≤ (3:ℝ)^k)) (by norm_num)).trans h
  obtain ⟨U,a,hu,_,hdist⟩ := aligned_eigenbasis (pathHamiltonian u)
    (isSelfAdjoint_pathHamiltonian u).isHermitian (pathDiagEnergy w) (by positivity : 0<2*A)
    (by dsimp only [M] at hr' ⊢; linarith only [hr',hsmall]) hsep hd
  exact ⟨U,a,hu,hdist⟩

#print axioms restore_edge
#print axioms child_frame
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
