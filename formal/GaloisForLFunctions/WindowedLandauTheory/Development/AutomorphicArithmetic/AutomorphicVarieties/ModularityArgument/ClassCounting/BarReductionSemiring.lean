import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GeneralLinearStabilization
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.AdditiveBarFunctions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Reduction, stabilization and diagonal replication act on bar chains of general linear groups. -/

noncomputable section

open UpperTheory.V.KL
open scoped Kronecker

namespace UpperTheory.V.ZK

def psi (R : Type) [CommRing R] (d n : ℕ) : GL (Fin n) R →* GL (Fin (d * n)) R :=
  Units.map
    { toFun := fun A => Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin d) (Fin d) R) ⊗ₖ A)
      map_one' := by simp
      map_mul' := fun A B => by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one] }

variable {k : Type} [Field k]

def red {R : Type} [CommRing R] (r : R →+* k) (n : ℕ) : GL (Fin n) R →* ((Fin n → k) ≃ₗ[k] (Fin n → k)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := k)).toMonoidHom.comp (Matrix.GeneralLinearGroup.map r))

structure IsPrimFam {R A B : Type} [CommRing R] [CommRing A] [AddCommGroup B] [Module A B] {m : ℕ}
    (Φ : ∀ n : ℕ, Ch A (GL (Fin n) R) (m + 1) →ₗ[A] B) : Prop where
  bdry : ∀ n z, Bd z → Φ n z = 0
  stab : ∀ n n' (h : n ≤ n') z, Cyc z → Φ n' (cm A (stab R n n' h) (m + 1) z) = Φ n z
  psi : ∀ d n z, Cyc z → Φ (d * n) (cm A (psi R d n) (m + 1) z) = (d : A) • Φ n z

def SPhi : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (A : Type) [CommRing A] (m : ℕ) (θ : Fam k A (m + 1)), IsAdd θ →
    ∀ (R : Type) [CommRing R] (r : R →+* k), IsPrimFam fun n => (θ (Fin n → k)).comp (cm A (red r n) (m + 1))

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.red
