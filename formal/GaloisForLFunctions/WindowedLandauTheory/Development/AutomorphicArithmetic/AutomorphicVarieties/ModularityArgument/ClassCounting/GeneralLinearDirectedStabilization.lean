import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GeneralLinearStabilization
import Mathlib.Algebra.Colimit.DirectLimit

/-! Stabilization maps form a directed system on general linear groups. -/

noncomputable section

namespace UpperTheory.V.KL

section Stab

variable (R : Type) [CommRing R]

instance stab_directedSystem : DirectedSystem (fun n : ℕ => GL (Fin n) R) (fun n m h => stab R n m h) where
  map_self n g := by
    ext i j
    simp [stab_apply]
  map_map k m n hnm hmk g := by
    ext i j
    simp only [stab_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

def GLinf : Type := DirectLimit (fun n : ℕ => GL (Fin n) R) (stab R)

instance : Group (GLinf R) := inferInstanceAs (Group (DirectLimit (fun n : ℕ => GL (Fin n) R) (stab R)))

def toGLinf (n : ℕ) : GL (Fin n) R →* GLinf R where
  toFun g := (⟦⟨n, g⟩⟧ : DirectLimit (fun n : ℕ => GL (Fin n) R) (stab R))
  map_one' := (DirectLimit.one_def n).symm
  map_mul' g g' := (DirectLimit.mul_def (G := fun n : ℕ => GL (Fin n) R) (f := stab R) n g g').symm

def Unimodular {n : ℕ} (v : Fin n → R) : Prop := Ideal.span (Set.range v) = ⊤

def StableRangeLe (s : ℕ) : Prop :=
  ∀ n, s ≤ n → ∀ r : Fin (n + 1) → R, Unimodular R r →
    ∃ t : Fin n → R, Unimodular R fun i => r i.castSucc + t i * r (Fin.last n)

end Stab

end UpperTheory.V.KL

#print axioms UpperTheory.V.KL.toGLinf
