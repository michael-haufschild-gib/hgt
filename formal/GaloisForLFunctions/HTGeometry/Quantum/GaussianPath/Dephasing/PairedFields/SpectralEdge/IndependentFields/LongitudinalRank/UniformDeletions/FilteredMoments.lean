import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.PowerTraces

/-! # Energy moments with an arbitrary finite set of spectral levels removed -/

open Matrix Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
noncomputable section
variable {R F I J S V : Type*} {g : ℕ}

private def addPower (k : Fin 2) (l : Fin (g+1)) : Fin (g+2) :=
  ⟨k.val+l.val,by have := k.isLt; have := l.isLt; omega⟩

/-- Multiply each response by a polynomial in the energy before forming
its moments. The same polynomial is used for all onsite directions. -/
def filterRows [CommRing R] (w : Fin (g+1)→R) (M : Matrix (Row I g) J R) :
    Matrix (Row I 0) J R
  | .inl k, j => ∑ l, w l*M (.inl (addPower k l)) j
  | .inr (i,_), j => ∑ l, w l*M (.inr (i,l)) j

theorem map_filterRows [CommRing R] [CommRing F] (φ : R→+*F) (w : Fin (g+1)→R)
    (M : Matrix (Row I g) J R) :
    (filterRows w M).map φ=filterRows (φ ∘ w) (M.map φ) := by
  ext r j
  rcases r with k|⟨i,k⟩ <;> simp only [Matrix.map_apply,filterRows,map_sum,map_mul,
    Function.comp_apply]

private theorem filter_mul [CommRing R] [Fintype J] (w : Fin (g+1)→R)
    (M : Matrix (Row I g) J R) (N : Matrix J V R) :
    filterRows w (M*N)=filterRows w M*N := by
  ext r j
  rcases r with k|⟨i,k⟩ <;>
    simp only [filterRows,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc] <;> rw [sum_comm]

theorem filtered_response [Field F] (w : Fin (g+1)→F) (E : S→F) (Q : S→I→F) :
    filterRows w (responseRows g E Q)=
      fun r s => responseRows 0 E Q r s*(vecPoly w).eval (E s) := by
  ext r s
  rcases r with k|⟨i,k⟩
  · simp only [filterRows,addPower,responseRows,vecPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,
      eval_X,pow_add,mul_sum]
    exact sum_congr rfl fun l _ => by ring
  · have hk : k.val=0 := by have := k.isLt; omega
    simp only [filterRows,responseRows,vecPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
      hk,pow_zero,mul_one,mul_sum]
    exact sum_congr rfl fun l _ => by ring

/-- Trace rows of a Hermitian matrix are the surviving weighted readings
times the energy Vandermonde, for any polynomial filter. -/
theorem filtered_physical {D : ℕ} (w : Fin (g+1)→ℂ) (M : Matrix (Fin D) (Fin D) ℂ)
    (A : I→Matrix (Fin D) (Fin D) ℂ) (U : unitaryGroup (Fin D) ℂ) (E : Fin D→ℂ)
    (he : M=U.val*diagonal E*U.valᴴ) :
    filterRows w (momentRows (g:=g) M A)=
      (Matrix.of fun r s => responseRows 0 E (fun j i => (U.valᴴ*A i*U.val) j j) r s*
        (vecPoly w).eval (E s))*vandermonde E := by
  rw [moments_eq_power M A U E he,filter_mul,filtered_response]
  rfl

#print axioms filtered_physical
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
