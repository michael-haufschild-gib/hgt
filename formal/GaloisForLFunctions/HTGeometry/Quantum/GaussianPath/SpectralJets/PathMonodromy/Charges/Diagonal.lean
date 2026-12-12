import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.BinaryCarriers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.CoordinateSlope
import GaloisForLFunctions.HTGeometry.SortedSpectrumGapExtremality
import GaloisForLFunctions.HTGeometry.PathDiagonalCarrier
import GaloisForLFunctions.HTGeometry.PathChainLabelIdentification

/-! # All longitudinal first derivatives at a simple diagonal chain -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets SpectralJets.IsospectralFrames SpectralJets.OrderedCrossings SpectralSorting

variable {n D K : ℕ}

/-- One index for each onsite Z and each adjacent ZZ. -/
abbrev Longitudinal (n : ℕ) := Fin (n+2) ⊕ Fin (n+1)

def axisLabel : Longitudinal n → PathLabel n
  | .inl i => .inl (i,2)
  | .inr i => .inr (i,2,2)

def field (n : ℕ) (i : Longitudinal n) := (pathCoeffEquiv n).symm (axisLabel i)

theorem field_injective (n : ℕ) : Function.Injective (field n) := by
  intro a b h
  have he := (pathCoeffEquiv n).symm.injective h
  cases a <;> cases b <;> simp_all only [axisLabel,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,and_true]

theorem field_diagonal (a : Longitudinal n) (i j : Fin (2^(n+2))) (hij : i ≠ j) :
    chainPauliFin (n+2) (field n a) i j = 0 := by
  have he : ((Fintype.equivFin (ChainLabel (n+2))).symm (field n a)).val = pathWord (axisLabel a) := by
    simp only [field,pathCoeffEquiv,Equiv.symm_trans_apply,Equiv.symm_symm,
      Equiv.symm_apply_apply,pathLabelEquiv_val]
  have hn := (qubitConfigFin (n+2)).symm.injective.ne hij
  rw [chainPauliFin,he,reindex_apply,submatrix_apply]
  cases a with
  | inl i =>
    rw [axisLabel,pathWord,onsiteWord_two,finitePauliMatrix_pauliZSetLabel,if_neg hn]
  | inr j =>
    rw [axisLabel,pathWord,couplingWord_zz,finitePauliMatrix_pauliZSetLabel,if_neg hn]

/-- The uncoupled computational basis labels can be numbered so that
the spectral packet is a centered dyadic grid of unit spacing. -/
theorem diagonal_witness (n : ℕ) :
    ∃ (x : Coeff (n+2) → ℝ) (d : Fin (2^(n+2)) → ℝ), Function.Injective d ∧
      spectralEnsembleMatrix (chainPauliFin (n+2)) x = diagonal (fun j => (d j : ℂ)) := by
  obtain ⟨p,q,h⟩ := binary_character_generators n {0} (Finset.singleton_nonempty _)
  let e := (qubitConfigFin (n+2)).symm.trans (codeEquiv p)
  let d (i : Fin (2^(n+2))) := (Nat.ofBits (e i) : ℝ) - (∑ k : Fin (n+2), (2:ℝ)^k.val)/2
  refine ⟨fun a => binaryShell n p q 0 (pathCoeffEquiv n a),d,?_,?_⟩
  · intro i j he
    apply e.injective
    apply (binaryIndex (n+2)).injective
    exact Fin.ext (Nat.cast_injective (R := ℝ) (sub_left_inj.mp he))
  · rw [←reindex_pathHamiltonian,h]
    ext i j
    simp only [reindex_apply,submatrix_apply,diagonal_apply,(qubitConfigFin (n+2)).symm.injective.eq_iff,
      zero_mul,add_zero,d,e,Equiv.trans_apply]

private def point (i : Fin D) : Box D := diagonal (fun j => if j=i then 1 else 0)

private theorem point_trace (i : Fin D) : trace (point i) = 1 := by
  simp [point,trace_diagonal]

private theorem point_product (i : Fin D) (A : Box D) : trace (point i * A) = A i i := by
  simp [trace,diag_apply,point,diagonal_mul,ite_mul]

private theorem left_point (d : Fin D → ℝ) (i : Fin D) :
    diagonal (fun j => (d j : ℂ)) * point i = d i • point i := by
  ext j l
  by_cases hj : j = l
  · subst l
    by_cases h : j = i <;> simp [point,h,Complex.real_smul]
  simp [point,diagonal_apply_ne _ hj]

private theorem right_point (d : Fin D → ℝ) (i : Fin D) :
    point i * diagonal (fun j => (d j : ℂ)) = d i • point i := by
  rw [←left_point,point,diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

/-- The derivatives in any physical directions at this point are their
diagonal entries, read at the same permutation for all directions. -/
theorem diagonal_response {P : Fin n → Box D} (hP : ∀ a, (P a).IsHermitian)
    (x : Fin n → ℝ) (d : Fin D → ℝ) (hd : Function.Injective d)
    (he : spectralEnsembleMatrix P x = diagonal (fun j => (d j : ℂ))) :
    x ∈ simpleEnsembleLocus hP ∧ ∃ σ : Equiv.Perm (Fin D), ∀ i a,
      (realMixed [a] (fun y => sortedEnsembleSpectrum hP y (σ i)) x : ℂ) = P a i i := by
  let H := isHermitian_spectralEnsembleMatrix hP x
  have hex (i) : ∃ j, H.eigenvalues j = d i := by
    apply sector_energy H (show trace (point i) ≠ 0 by rw [point_trace]; exact one_ne_zero)
    rw [he,left_point]
  choose s hs using hex
  have hsi : Function.Injective s := fun i j h => hd (by rw [←hs,←hs,h])
  let τ := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsi)
  have hx : x ∈ simpleEnsembleLocus hP := by
    intro i j
    obtain ⟨i,rfl⟩ := τ.surjective i
    obtain ⟨j,rfl⟩ := τ.surjective j
    change H.eigenvalues (s i) = H.eigenvalues (s j) → _
    rw [hs,hs]
    exact fun h => congrArg τ (hd h)
  let σ := τ.trans (Tuple.sort H.eigenvalues).symm
  have hσ (i) : sortedEnsembleSpectrum hP x (σ i) = d i :=
    (sortedTuple_symm_apply H.eigenvalues (τ i)).trans (hs i)
  refine ⟨hx,σ,fun i a => ?_⟩
  have h := coordinate_slope hP x hx (σ i) a (point i) (by rw [he,hσ,left_point])
    (by rw [he,hσ,right_point])
  rwa [point_trace,point_product,mul_one,eq_comm] at h

#print axioms diagonal_response
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
