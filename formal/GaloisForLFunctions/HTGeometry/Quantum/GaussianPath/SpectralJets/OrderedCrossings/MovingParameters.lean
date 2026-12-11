import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SpectralDifferences
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.OrderedBound
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.PathChainLabelIdentification

/-! # Stability and homogeneity of the ordered physical energy vector -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

private theorem common_order {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (q : I ≃ Fin D) :
    ∃ e : Fin D ≃ I, ∀ (M : Matrix I I ℂ) (h : M.IsHermitian),
      sortedTuple (h.eigenvalues ∘ q.symm)=h.eigenvalues ∘ e := by
  obtain rfl : D=Fintype.card I := ((Fintype.card_congr q).trans (Fintype.card_fin D)).symm
  let b : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e := Fin.revPerm.trans b
  refine ⟨e,fun M h => ?_⟩
  have hm : Monotone ((h.eigenvalues ∘ q.symm) ∘ (e.trans q)) := by
    intro i j hij
    simp only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply,e,
      Matrix.IsHermitian.eigenvalues,Fin.revPerm_apply,b]
    exact h.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)
  have he := (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm).symm
  funext j
  simpa only [sortedTuple,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply] using congrFun he j

/-- A change bounded by ε per coupling displaces every ordered energy
by at most the number of couplings times ε. -/
theorem ordered_box {n : ℕ} (u v : PathShell n) {ε : ℝ} (hε : ∀ i, |u i-v i|≤ε)
    (j : Fin (2^(n+2))) : |orderedLevels u j-orderedLevels v j|≤Fintype.card (PathLabel n)*ε := by
  obtain ⟨e,he⟩ := common_order (qubitConfigFin (n+2))
  rw [orderedLevels,orderedLevels,he,he]
  have hh := Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.ordered_displacement
    (isSelfAdjoint_pathHamiltonian u).isHermitian (isSelfAdjoint_pathHamiltonian v).isHermitian (e j)
  refine hh.trans ?_
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,←sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have h (i : PathLabel n) : ‖((u i:ℝ):ℂ) • finitePauliMatrix (pathWord i)-
      ((v i:ℝ):ℂ) • finitePauliMatrix (pathWord i)‖≤ε := by
    rw [←sub_smul,←Complex.ofReal_sub,norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hε i
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => h i)

private theorem powers_ordered {n : ℕ} (u : PathShell n) (p : ℕ) :
    ∑ i,(orderedLevels u i)^p=((pathHamiltonian u)^p).trace.re := by
  rw [orderedLevels,sum_pow_sortedTuple]
  let q := (qubitConfigFin (n+2)).symm
  let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
  change ∑ i,(E (q i))^p=_
  exact (Equiv.sum_comp q (fun i => (E i)^p)).trans (sum_pow_eigenvalues_eq_trace_pow_re' _ p)

/-- Positive rescaling of every interaction rescales each sorted energy. -/
theorem ordered_scale {n : ℕ} (u : PathShell n) {s : ℝ} (hs : 0<s) :
    orderedLevels (WithLp.toLp 2 (fun i => s*u i) : PathShell n)=fun j => s*orderedLevels u j := by
  let v : PathShell n := WithLp.toLp 2 (fun i => s*u i)
  have hmat : pathHamiltonian v=(s:ℂ) • pathHamiltonian u := by
    rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
    exact congrArg (fun x : ℂ => x • finitePauliMatrix (pathWord i)) (Complex.ofReal_mul s (u i))
  apply eq_of_monotone_of_sum_pow_eq (monotone_sortedTuple _) (fun i j hij =>
    mul_le_mul_of_nonneg_left (monotone_sortedTuple _ hij) hs.le)
  intro p
  change ∑ i,(orderedLevels v i)^p=∑ i,(s*orderedLevels u i)^p
  simp only [mul_pow,←Finset.mul_sum,powers_ordered,hmat,smul_pow,Matrix.trace_smul,smul_eq_mul,
    ←Complex.ofReal_pow,Complex.re_ofReal_mul]

#print axioms ordered_box
#print axioms ordered_scale
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
