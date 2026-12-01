import Mathlib

/-! Positive and negative spectral counts of a Hermitian matrix. -/

noncomputable section

open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct

namespace GlobalTheory.LKTrip

def sigPosH {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : ℕ :=
  Fintype.card {i : Fin n // 0 < hA.eigenvalues i}

def sigNegH {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : ℕ :=
  Fintype.card {i : Fin n // hA.eigenvalues i < 0}

end GlobalTheory.LKTrip

#print axioms GlobalTheory.LKTrip.sigPosH
