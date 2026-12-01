import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.ProductInputs.ArbitraryBases
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedIsingTube

/-! # Physical circuit cost of an arbitrary product frame -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open DiagonalSynthesis SpanningDensity.ProductInputs
open private realizes_one_twoQubitLiftMatrix_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedIsingTube
noncomputable section

private theorem one_factor {K : ℕ} (a b : Fin K) (hab : a≠b) (B : unitaryGroup Bool ℂ) :
    Realizes 1 (finiteLocalMatrix fun i => if i=a then B.val else 1) := by
  classical
  let G := Quantum.tensorGate B (1 : unitaryGroup Bool ℂ)
  convert realizes_one_twoQubitLiftMatrix_unitary a b hab G using 1
  ext x y
  change (∏ i : Fin K, (if i=a then B.val else 1) (x i) (y i))=_
  rw [←mul_prod_erase univ _ (mem_univ a)]
  simp only [ite_true]
  let e := splitTwoQubitConfig a b hab
  change _=B.val (x a) (y a)*(1:Matrix Bool Bool ℂ) (x b) (y b)*(1:Matrix _ _ ℂ) (e x).2 (e y).2
  by_cases h : ∀ i, i≠a → x i=y i
  · have hrest : (e x).2=(e y).2 := funext fun i => h i.val i.2.1
    rw [h b hab.symm,hrest,Matrix.one_apply_eq,Matrix.one_apply_eq,mul_one,mul_one]
    rw [prod_eq_one (fun i hi => by
      rw [if_neg (ne_of_mem_erase hi),h i (ne_of_mem_erase hi),Matrix.one_apply_eq]),mul_one]
  · push Not at h
    obtain ⟨i,hia,hi⟩ := h
    rw [prod_eq_zero (mem_erase.mpr ⟨hia,mem_univ i⟩) (by rw [if_neg hia,Matrix.one_apply_ne hi]),mul_zero]
    by_cases hib : i=b
    · subst i
      rw [Matrix.one_apply_ne hi,mul_zero,zero_mul]
    · have hrest : (e x).2≠(e y).2 := fun he => hi (congrFun he ⟨i,hia,hib⟩)
      rw [Matrix.one_apply_ne hrest,mul_zero]

/-- Independent single-site basis changes use at most one physical
two-qubit gate per wire, up to an overall scalar. -/
theorem product_frame_realizes {K : ℕ} (hK : 2≤K) (B : Fin K → unitaryGroup Bool ℂ) :
    Realizes K (basisUnitary B).val := by
  classical
  have step (a : Fin K) : Realizes 1 (finiteLocalMatrix fun i => if i=a then (B a).val else 1) := by
    letI : Nontrivial (Fin K) := Fin.nontrivial_iff_two_le.mpr hK
    obtain ⟨b,hb⟩ := exists_ne a
    exact one_factor a b hb.symm (B a)
  let M (S : Finset (Fin K)) := finiteLocalMatrix fun i => if i∈S then (B i).val else 1
  have hall (S : Finset (Fin K)) : Realizes S.card (M S) := by
    induction S using Finset.induction_on with
    | empty => simpa [M,finiteLocalMatrix_one] using Realizes.one K
    | insert a S ha ih =>
      have hid : M (insert a S)=(finiteLocalMatrix fun i => if i=a then (B a).val else 1)*M S := by
        dsimp only [M]
        rw [finiteLocalMatrix_mul]
        congr 1
        funext i
        by_cases h : i=a
        · subst i; simp [ha]
        · simp [h]
      rw [hid,card_insert_of_notMem ha,add_comm]
      exact (step a).mul ih
  simpa [M,basisUnitary] using hall univ

#print axioms product_frame_realizes
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
