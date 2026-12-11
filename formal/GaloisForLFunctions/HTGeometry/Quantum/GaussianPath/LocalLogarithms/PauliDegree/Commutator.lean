import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.PauliDegree.Rank
import GaloisForLFunctions.HTGeometry.ChainShellCommutator
import GaloisForLFunctions.HTGeometry.PathShellDelayFloor

/-! # Rank of a nonzero local commutator

Only overlapping Pauli words contribute. The commutator loses at least
one degree compared with the ordinary product.
-/
open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
noncomputable section

private theorem word_bracket {n : ℕ} (P Q : Fin n→Option (Fin 3)) {a b : ℤ}
    (hp : (pauliWeight P:ℤ) ≤ a) (hq : (pauliWeight Q:ℤ) ≤ b) :
    finitePauliMatrix P*finitePauliMatrix Q-finitePauliMatrix Q*finitePauliMatrix P∈degreeSpan n (a+b-1) := by
  rw [finitePauliMatrix_commutator]
  change (optPhaseProd P Q-optPhaseProd Q P) • finitePauliMatrix (optMulLabel P Q)∈_
  by_cases hdis : Disjoint (labelSupport P) (labelSupport Q)
  · rw [optPhaseProd_sub_eq_zero_of_disjoint hdis,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨optMulLabel P Q,?_,rfl⟩
  have hsub := Finset.card_le_card (labelSupport_optMulLabel_subset P Q)
  have hcount := Finset.card_union_add_card_inter (labelSupport P) (labelSupport Q)
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hdis
  have hmeet := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hj⟩⟩
  change ((labelSupport P).card:ℤ) ≤ a at hp
  change ((labelSupport Q).card:ℤ) ≤ b at hq
  change ((labelSupport (optMulLabel P Q)).card:ℤ) ≤ a+b-1
  omega

/-- Two Pauli polynomials of degrees a and b have commutator of
degree at most a+b−1. This includes the scalar case. -/
theorem bracket_mem {n : ℕ} {a b : ℤ} {A B : Mat n} (hA : A∈degreeSpan n a)
    (hB : B∈degreeSpan n b) : A*B-B*A∈degreeSpan n (a+b-1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨P,hp,rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨Q,hq,rfl⟩
      exact word_bracket P Q hp hq
    · simp only [mul_zero,zero_mul,sub_zero,Submodule.zero_mem]
    · intro X Y _ _ hX hY
      rw [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
      exact Submodule.add_mem _ hX hY
    · intro z X _ hX
      rw [Matrix.mul_smul,Matrix.smul_mul,←smul_sub]
      exact Submodule.smul_mem _ z hX
  · simp only [mul_zero,zero_mul,sub_zero,Submodule.zero_mem]
  · intro X Y _ _ hX hY
    rw [Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hX hY
  · intro z X _ hX
    rw [Matrix.smul_mul,Matrix.mul_smul,←smul_sub]
    exact Submodule.smul_mem _ z hX

/-- The physical onsite and nearest-neighbour generator has degree two
in the complex Pauli filtration. -/
theorem path_degree {n : ℕ} (u : PathShell n) : pathHamiltonian u∈degreeSpan (n+2) 2 := by
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨_,?_,rfl⟩
    change ((labelSupport (chainSiteLabel p)).card:ℤ) ≤ 2
    rw [card_labelSupport_chainSiteLabel]; norm_num
  · apply Submodule.sum_mem
    intro e _
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨_,?_,rfl⟩
    change ((labelSupport (chainEdgeLabel (e,p))).card:ℤ) ≤ 2
    rw [card_labelSupport_chainEdgeLabel]; norm_num

/-- Any degree-r observable that changes energy has a commutator of
rank at least 2^(K-r-1) on every K-qubit path. -/
theorem path_bracket_rank {n r : ℕ} (u : PathShell n) {A : Mat (n+2)}
    (hA : A∈degreeSpan (n+2) r) (h : pathHamiltonian u*A≠A*pathHamiltonian u) :
    2^(n+2-(r+1)) ≤ (pathHamiltonian u*A-A*pathHamiltonian u).rank := by
  apply rank_floor (d:=r+1) _ (sub_ne_zero.mpr h)
  have he : (2:ℤ)+r-1=(r+1:ℕ) := by omega
  simpa only [he] using bracket_mem (path_degree u) hA

#print axioms path_bracket_rank
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
