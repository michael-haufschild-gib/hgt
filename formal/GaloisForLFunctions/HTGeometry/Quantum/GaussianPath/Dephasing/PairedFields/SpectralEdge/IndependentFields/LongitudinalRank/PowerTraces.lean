import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.ResponseRows
import GaloisForLFunctions.HTGeometry.LinearIndependenceMinorTransfer
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Doublets.TraceMinors

/-! # Detecting the weighted response rank by ordinary matrix traces -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
noncomputable section
variable {I R : Type*} [Fintype I] {D g : ℕ}

/-- Every entry is a polynomial in the Hamiltonian coefficients when
the measuring operators are fixed. The row index retains its energy power. -/
def momentRows [CommRing R] (M : Matrix (Fin D) (Fin D) R) (A : I→Matrix (Fin D) (Fin D) R) :
    Matrix (Row I g) (Fin D) R
  | .inl k, j => (M^(k.val+j.val)).trace
  | .inr (i,k), j => (A i*M^(k.val+j.val)).trace

theorem map_momentRows {L : Type*} [CommRing R] [CommRing L] (φ : R→+*L)
    (M : Matrix (Fin D) (Fin D) R) (A : I→Matrix (Fin D) (Fin D) R) :
    (momentRows (g:=g) M A).map φ=momentRows (g:=g) (φ.mapMatrix M) (fun i => φ.mapMatrix (A i)) := by
  ext r j
  rcases r with k|⟨i,k⟩
  · change φ (M^(k.val+j.val)).trace = ((φ.mapMatrix M)^(k.val+j.val)).trace
    rw [←trace_mapMatrix,map_pow]
  · change φ (A i*M^(k.val+j.val)).trace = (φ.mapMatrix (A i)*(φ.mapMatrix M)^(k.val+j.val)).trace
    rw [←trace_mapMatrix,map_mul,map_pow]

/-- The trace moments are the measured rows in the energy basis,
right-multiplied by the ordinary Vandermonde matrix of that spectrum. -/
theorem moments_eq_power (M : Matrix (Fin D) (Fin D) ℂ) (A : I→Matrix (Fin D) (Fin D) ℂ)
    (U : unitaryGroup (Fin D) ℂ) (E : Fin D→ℂ) (he : M=U.val*diagonal E*U.valᴴ) :
    momentRows (g:=g) M A=responseRows g E (fun s i => (U.valᴴ*A i*U.val) s s)*vandermonde E := by
  have hl : U.valᴴ*U.val=1 := (Unitary.mem_iff.mp U.2).1
  have hr : U.val*U.valᴴ=1 := (Unitary.mem_iff.mp U.2).2
  have hp (k : ℕ) : M^k=U.val*diagonal (fun s => E s^k)*U.valᴴ := by
    induction k with
    | zero =>
      simp only [pow_zero,diagonal_one,mul_one,hr]
    | succ k ih =>
      rw [pow_succ,ih,he]
      calc
        _ = U.val*(diagonal (fun s => E s^k)*(U.valᴴ*U.val)*diagonal E)*U.valᴴ := by
          simp only [mul_assoc]
        _ = _ := by rw [hl,mul_one,Matrix.diagonal_mul_diagonal]; simp only [pow_succ]
  have tr (B : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
      (B*M^k).trace=∑ s, (U.valᴴ*B*U.val) s s*E s^k := by
    rw [hp]
    calc
      _ = ((B*U.val*diagonal (fun s => E s^k))*U.valᴴ).trace := by simp only [mul_assoc]
      _ = ((U.valᴴ*B*U.val)*diagonal (fun s => E s^k)).trace := by
        rw [Matrix.trace_mul_comm _ U.valᴴ]; simp only [mul_assoc]
      _ = _ := by simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]
  ext r j
  rcases r with k|⟨i,k⟩
  · have h := tr 1 (k.val+j.val)
    simp only [one_mul,mul_one,hl,Matrix.one_apply_eq] at h
    simpa only [one_mul,pow_add,momentRows,Matrix.mul_apply,
      responseRows,Matrix.vandermonde_apply] using h
  · simpa only [momentRows,Matrix.mul_apply,responseRows,Matrix.vandermonde_apply,pow_add,mul_assoc]
      using tr (A i) (k.val+j.val)

/-- Right multiplication by an invertible Vandermonde preserves the
independent rows. The reverse implication never needs distinct levels. -/
theorem independent_power {J : Type*} (A : Matrix J (Fin D) ℂ) (E : Fin D→ℂ)
    (hE : Function.Injective E) : LinearIndependent ℂ (A*vandermonde E) ↔ LinearIndependent ℂ A := by
  let V := vandermonde E
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hE)
  have descend (B : Matrix J (Fin D) ℂ) (Z : Matrix (Fin D) (Fin D) ℂ)
      (hi : LinearIndependent ℂ (B*Z)) : LinearIndependent ℂ B :=
    LinearIndependent.of_comp Z.vecMulLinear hi
  constructor
  · exact descend A V
  · intro hi
    apply descend (A*V) V⁻¹
    rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hV,Matrix.mul_one]

#print axioms moments_eq_power
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
