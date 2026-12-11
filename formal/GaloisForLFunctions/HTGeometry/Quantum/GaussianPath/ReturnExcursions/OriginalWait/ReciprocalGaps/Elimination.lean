import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Numerator
import GaloisForLFunctions.HTGeometry.ShellQuadraticRateGlobalisation

/-! # Descending a reciprocal-gap numerator to characteristic coefficients -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Matrix Finset MvPolynomial
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

private def orbit (F : MvPolynomial I ℂ) := ∏ s : Equiv.Perm I, rename (s : I → I) F

private theorem orbit_symmetric (F : MvPolynomial I ℂ) : (orbit F).IsSymmetric := by
  apply isSymmetric_prod_of_equivariant
  intro τ s
  exact rename_rename _ _ _

private def coefficient (F : MvPolynomial I ℂ) : MvPolynomial (Fin (Fintype.card I)) ℂ :=
  (esymmAlgEquiv I ℂ rfl).symm ⟨orbit F,orbit_symmetric F⟩

private theorem eval_coefficient (F : MvPolynomial I ℂ) (E : I → ℂ) :
    aeval (fun i : Fin (Fintype.card I) => aeval E (esymm I ℂ (i.val+1))) (coefficient F) =
      ∏ s : Equiv.Perm I, eval (E ∘ s) F := by
  have he : (esymmAlgHom I ℂ (Fintype.card I) (coefficient F)).val=orbit F :=
    congrArg Subtype.val ((esymmAlgEquiv I ℂ rfl).apply_symm_apply ⟨_,orbit_symmetric F⟩)
  have h := congrArg (aeval E) he
  rw [esymmAlgHom_apply] at h
  rw [comp_aeval_apply] at h
  refine h.trans ?_
  change eval E (orbit F)=_
  simp only [orbit,map_prod,eval_rename]

private theorem signed_coeff {H : Matrix I I ℂ} (E : I → ℂ)
    (he : H.charpoly = ∏ i, (Polynomial.X-Polynomial.C (E i))) (j : Fin (Fintype.card I)) :
    (-1:ℂ)^(j.val+1)*H.charpoly.coeff (Fintype.card I-(j.val+1)) =
      aeval E (esymm I ℂ (j.val+1)) := by
  let S := univ.val.map E
  let N := Fintype.card I
  have hS : S.card=N := by simp only [S,Multiset.card_map,←Finset.card_def,card_univ,N]
  have hP : H.charpoly=(S.map fun z => Polynomial.X-Polynomial.C z).prod := by
    rw [he,show S=univ.val.map E from rfl,Multiset.map_map]
    rfl
  have hj := j.isLt
  have hsub : N-(N-(j.val+1))=j.val+1 := by dsimp only [N]; omega
  have hv := S.prod_X_sub_C_coeff (k:=N-(j.val+1)) (by rw [hS]; omega)
  rw [hS,hsub,←hP] at hv
  rw [hv,←mul_assoc,←pow_add,show j.val+1+(j.val+1)=2*(j.val+1) by omega,pow_mul]
  norm_num only [even_two.neg_one_pow,one_pow,one_mul]
  exact (aeval_esymm_eq_multiset_esymm I ℂ (j.val+1) E).symm

/-- The physical obstruction is one polynomial in the original Hamiltonian coordinates. -/
def obstruction {m : ℕ} (P : Fin m → Matrix I I ℂ) (a : I) (c : Row a → ℝ) :
    MvPolynomial (Fin m) ℂ :=
  aeval (matrixCharacteristicElementaryPolynomial (genericShellMatrix P))
    (coefficient (numerator X a (fun j => C (c j:ℂ))))

/-- Evaluation on any complete packet, with multiplicities, gives the product
of the cleared relation over all spectral orderings. -/
theorem eval_obstruction {m : ℕ} (P : Fin m → Matrix I I ℂ) (a : I) (c : Row a → ℝ)
    (z : Fin m → ℂ) (E : I → ℝ)
    (he : (∑ i, z i • P i).charpoly=∏ i, (Polynomial.X-Polynomial.C (E i:ℂ))) :
    eval z (obstruction P a c)=((∏ s : Equiv.Perm I, numerator (E ∘ s) a c : ℝ):ℂ) := by
  let M := genericShellMatrix P
  let v := fun i => (E i:ℂ)
  let F := numerator (X : I → MvPolynomial I ℂ) a (fun j => C (c j:ℂ))
  have hV (j) : eval z (matrixCharacteristicElementaryPolynomial M j) =
      aeval v (esymm I ℂ (j.val+1)) := by
    change eval₂ (RingHom.id ℂ) z _=_
    rw [eval_matrixCharacteristicElementaryPolynomial,map_genericShellMatrix]
    exact signed_coeff v he j
  change aeval z (aeval (matrixCharacteristicElementaryPolynomial M) (coefficient F))=_
  rw [comp_aeval_apply]
  have hV' (j) : aeval z (matrixCharacteristicElementaryPolynomial M j)=_ := hV j
  simp_rw [hV']
  rw [eval_coefficient,Complex.ofReal_prod]
  apply prod_congr rfl
  intro s _
  change eval (v ∘ s) (numerator X a (fun j => C (c j:ℂ))) =
    Complex.ofRealHom (numerator (E ∘ s) a c)
  rw [map_numerator,map_numerator]
  congr 1
  · funext i; simp only [Function.comp_apply,eval_X]; rfl
  · funext j; simp only [Function.comp_apply,eval_C]; rfl

#print axioms eval_obstruction
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
