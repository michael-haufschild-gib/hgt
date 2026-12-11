import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.FormalJets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.TraceGram
import Mathlib.LinearAlgebra.Vandermonde

/-! # Trace elimination of two spectral roots with a single isolated pivot -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Matrix MvPolynomial SpectralJets Finset
open scoped Classical
variable {ι R S : Type*} [Fintype ι] [CommRing R] [Field S] {D : ℕ}

private def extend (M : Matrix (Fin D) (Fin D) (MvPolynomial ι R)) :
    Matrix (Fin D) (Fin D) (MvPolynomial (Option ι) R) :=
  (rename (Option.some : ι→Option ι)).toRingHom.mapMatrix M

/-- The first Gram eliminates the partner on a fixed anchor; the second eliminates
the anchor after multiplying each Vandermonde row by the first detector. -/
def detector (M : Matrix (Fin D) (Fin D) (MvPolynomial ι R))
    (f : Fin D→PairPoly ι R) : MvPolynomial ι R :=
  let P := gram (extend M) f
  gram M (fun i => X none^i.val*P)

theorem detector_degree [Nontrivial R] (M : Matrix (Fin D) (Fin D) (MvPolynomial ι R))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) (f : Fin D→PairPoly ι R) (B : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ B) :
    (detector M f).totalDegree ≤ D*(2*(D+D*(2*B))) := by
  have hExt (i j) : ((extend M) i j).totalDegree ≤ 1 := (totalDegree_rename_le ..).trans (hM i j)
  have hP := gram_degree (extend M) hExt f B hf
  apply gram_degree M hM _ _ (fun i => (totalDegree_mul _ _).trans ?_)
  rw [totalDegree_X_pow]
  exact Nat.add_le_add i.isLt.le hP

omit [Fintype ι] in
private theorem extended_trace (M : Matrix (Fin D) (Fin D) (MvPolynomial ι R))
    (φ : R→+*S) (x : ι→S) (E : Fin D→S) (v : S)
    (htr : ∀ k : ℕ, eval₂Hom φ x (M^k).trace=∑ j, (E j)^k) (k : ℕ) :
    eval₂Hom φ (fun o => o.elim v x) ((extend M)^k).trace=∑ j, (E j)^k := by
  rw [extend,←map_pow,trace_mapMatrix]
  change eval₂ φ _ (rename _ (M^k).trace)=_
  rw [eval₂_rename]
  exact htr k

/-- The physical multiple-partner determinant must be nonzero at every anchor.
Squaring removes signs; the Vandermonde is nonzero at a simple spectrum. -/
theorem eval_detector_ne {M : Matrix (Fin D) (Fin D) (MvPolynomial ι R)}
    (f : Fin D→PairPoly ι R) (φ : R→+*S) (x : ι→S) (E : Fin D→S) (hi : Function.Injective E)
    (htr : ∀ k : ℕ, eval₂Hom φ x (M^k).trace=∑ j, (E j)^k) :
    eval₂Hom φ x (detector M f)≠0 ↔ ∀ a,
      (Matrix.of fun i j => eval₂ φ (fun o : Option (Option ι) => o.elim (E j) (fun y => y.elim (E a) x)) (f i)).det≠0 := by
  let P := gram (extend M) f
  let d (j : Fin D) := eval₂ φ (fun y : Option ι => y.elim (E j) x) P
  have hd (j) := eval_gram (extend M) φ (fun y : Option ι => y.elim (E j) x) E (extended_trace M φ x E (E j) htr) f
  rw [detector,eval_gram M φ x E htr]
  have he : (Matrix.of fun (i j : Fin D) => eval₂ φ (fun o : Option ι => o.elim (E j) x)
      (X none^i.val*P))=(vandermonde E)ᵀ*diagonal d := by
    ext i j
    simp only [Matrix.of_apply,eval₂_mul,eval₂_pow,eval₂_X,Option.elim_none,Matrix.mul_diagonal,
      Matrix.transpose_apply,vandermonde_apply,d]
  rw [he,det_mul,det_transpose,det_diagonal]
  have hV := (det_vandermonde_ne_zero_iff).mpr hi
  simp only [ne_eq,pow_eq_zero_iff,OfNat.ofNat_ne_zero,not_false_eq_true,mul_ne_zero_iff,hV,true_and,
    Finset.prod_ne_zero_iff,mem_univ,forall_const]
  apply forall_congr' fun j => ?_
  change eval₂Hom φ _ P≠0 ↔ _
  rw [hd j]
  exact pow_ne_zero_iff (by decide)

#print axioms detector_degree
#print axioms eval_detector_ne
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Matrix Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Column a is supported on row k. Its unit pivot makes the rest of that row
irrelevant to the determinant. All surviving column weights then factor out. -/
theorem isolated_pivot (k a : I) (A B : Matrix I I ℂ) (d : I→ℂ)
    (hp : A k a=B k a*d a) (hzero : ∀ i, i≠k → A i a=0 ∧ B i a=0)
    (hcol : ∀ i j, i≠k → A i j=B i j*d j) : A.det=B.det*∏ j, d j := by
  rw [_root_.Matrix.det_apply',_root_.Matrix.det_apply',sum_mul]
  apply sum_congr rfl
  intro π _
  by_cases he : π a=k
  · rw [mul_assoc,←prod_mul_distrib]
    apply congrArg (fun z : ℂ => _*z)
    apply prod_congr rfl
    intro j _
    by_cases hj : j=a
    · subst j; rw [he]; exact hp
    · exact hcol _ _ (fun h => hj (π.injective (h.trans he.symm)))
  · obtain ⟨hA,hB⟩ := hzero _ he
    rw [prod_eq_zero (f:=fun j => A (π j) j) (mem_univ a) hA,prod_eq_zero (f:=fun j => B (π j) j) (mem_univ a) hB,mul_zero,zero_mul]

#print axioms isolated_pivot
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
