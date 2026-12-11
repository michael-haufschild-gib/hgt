import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.PauliDegree.Blocks
import GaloisForLFunctions.HTGeometry.LinearAlgebra.BlockTriangularRank
import GaloisForLFunctions.HTGeometry.MatrixRankSubadditive
import GaloisForLFunctions.HTGeometry.ChainRankStabilization

/-! # Minimum rank at bounded Pauli degree -/
open Matrix
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
noncomputable section

private def splitEquiv (n : ℕ) : Config n ⊕ Config n ≃ Config (n+1) :=
  (show (Config n ⊕ Config n) ≃ Config n × Bool from
    { toFun := Sum.elim (fun x => (x,false)) (fun x => (x,true))
      invFun := fun (x,b) => if b then Sum.inr x else Sum.inl x
      left_inv := fun z => by cases z <;> rfl
      right_inv := fun z => by obtain ⟨x,b⟩ := z; cases b <;> rfl }).trans (snocConfig n)

private theorem diagonal_le {n} (A : Mat (n+1)) (h : block false true A=0) :
    (block false false A).rank+(block true true A).rank ≤ A.rank := by
  let e := splitEquiv n
  have he : fromBlocks (block false false A) (block false true A) (block true false A)
      (block true true A)=A.submatrix e e := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [h] at he
  exact (diagonal_rank_le_fromBlocks_zero_upper _ _ _).trans_eq (congrArg Matrix.rank he |>.trans
    (Matrix.rank_submatrix A e e))

private theorem nonzero_block {n} {A : Mat (n+1)} (hn : A≠0) : ∃ b c, block b c A≠0 := by
  by_contra! h
  apply hn
  ext x y
  obtain ⟨⟨x,b⟩,rfl⟩ := (snocConfig n).surjective x
  obtain ⟨⟨y,c⟩,rfl⟩ := (snocConfig n).surjective y
  exact congrFun (congrFun (h b c) x) y

/-- Either a last-qubit block detects a word using that qubit, or the
operator has two identical diagonal blocks and its rank doubles. -/
private theorem pow_le_rank (n : ℕ) (d : ℤ) {A : Mat n} (h : A∈degreeSpan n d)
    (hn : A≠0) (k : ℕ) (hk : (k:ℤ)+d ≤ n) : 2^k ≤ A.rank := by
  induction n generalizing k d with
  | zero =>
    have hd := degree_nonneg h hn
    have hk0 : k=0 := by omega
    rw [hk0,pow_zero]
    exact Nat.pos_of_ne_zero (mt (DiffOp.rank_eq_zero_iff A).mp hn)
  | succ n ih =>
    by_cases ho : ∃ b c : Bool, b≠c ∧ block b c A≠0
    · obtain ⟨b,c,hbc,hB⟩ := ho
      exact (ih (d-1) (off_block_mem h hbc) hB k (by omega)).trans
        (Matrix.rank_submatrix_le A _ _)
    push Not at ho
    have hFT := ho false true Bool.false_ne_true
    have ranks := diagonal_le A hFT
    by_cases he : block false false A=block true true A
    · have hn₁ : block false false A≠0 := by
        obtain ⟨b,c,hbc⟩ := nonzero_block hn
        cases b <;> cases c
        · exact hbc
        · exact (hbc hFT).elim
        · exact (hbc (ho true false (Ne.symm Bool.false_ne_true))).elim
        · rwa [he]
      cases k with
      | zero => exact Nat.pos_of_ne_zero (mt (DiffOp.rank_eq_zero_iff A).mp hn)
      | succ k =>
        have hh := ih d (block_mem h false false) hn₁ k (by omega)
        rw [←he] at ranks
        rw [pow_succ]
        omega
    · have hb := ih (d-1) (diag_diff_mem h) (sub_ne_zero.mpr he) k (by omega)
      have hnrank : (-(block true true A)).rank ≤ (block true true A).rank := by
        simpa only [neg_one_smul] using rank_smul_le (-1:ℂ) (block true true A)
      rw [sub_eq_add_neg] at hb
      exact hb.trans ((rank_add_le_rank_add_rank _ _).trans
        ((Nat.add_le_add_left hnrank _).trans ranks))

/-- A nonzero complex linear combination of Pauli words of weight at
most d on n qubits has rank at least 2^(n-d). -/
theorem rank_floor {n d : ℕ} {A : Mat n} (h : A∈degreeSpan n d) (hn : A≠0) :
    2^(n-d) ≤ A.rank := by
  rcases le_total d n with hd|hd
  · exact pow_le_rank n d h hn (n-d) (by omega)
  · rw [Nat.sub_eq_zero_of_le hd,pow_zero]
    exact Nat.pos_of_ne_zero (mt (DiffOp.rank_eq_zero_iff A).mp hn)

#print axioms rank_floor
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
