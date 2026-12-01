import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockParabolicLevi
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! Ordered block coordinates identify the diagonal factors of a block
parabolic with general linear groups on finite initial segments. -/

noncomputable section

open Matrix NumberField IsDedekindDomain
open scoped Classical

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
  (v : HeightOneSpectrum (𝓞 F))

local notation "L" => HeightOneSpectrum.adicCompletion F v

variable (d : Fin m → ℕ) (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

def parabolicLabel (i : Fin n) : ℕ := (e.symm i).1.val

/-- Coordinates in a diagonal block, viewed as positions in the ambient matrix. -/
def blockCoordinate (j : Fin m) :
    Fin (d j) ≃ {i : Fin n // parabolicLabel d e i = j.val} where
  toFun x := ⟨e ⟨j, x⟩, by simp [parabolicLabel]⟩
  invFun x :=
    Fin.cast (congrArg d (Fin.ext x.prop : (e.symm x.val).1 = j)) (e.symm x.val).2
  left_inv x := Fin.ext (congrArg (fun y : Σ i : Fin m, Fin (d i) => y.2.val)
    (e.symm_apply_apply ⟨j, x⟩))
  right_inv x := by
    apply Subtype.ext
    apply e.symm.injective
    rw [e.symm_apply_apply]
    let y := e.symm x.val
    have he : y.1 = j := Fin.ext x.prop
    change (⟨j, Fin.cast (congrArg d he) y.2⟩ : Σ l : Fin m, Fin (d l)) = y
    obtain ⟨l, a⟩ := y
    cases he
    rfl

/-- The Levi projection in the chosen ordered block coordinates. -/
def coordinateLeviOver {k : Type} [Field k] :
    blockParabolic k (parabolicLabel d e) →* (∀ i : Fin m, GL (Fin (d i)) k) where
  toFun g i := Units.map (Matrix.reindexRingEquiv k (blockCoordinate d e i).symm).toMonoidHom
    (blockLevi g i.val)
  map_one' := by
    funext i
    simp only [map_one, Pi.one_apply]
  map_mul' g t := by
    funext i
    simp only [map_mul, Pi.mul_apply]

def coordinateLevi : blockParabolic L (parabolicLabel d e) →* (∀ i : Fin m, GL (Fin (d i)) L) :=
  coordinateLeviOver d e

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.coordinateLevi
