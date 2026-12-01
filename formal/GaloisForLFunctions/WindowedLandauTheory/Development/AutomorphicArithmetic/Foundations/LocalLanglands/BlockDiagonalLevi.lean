import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCoordinates
import Mathlib.Algebra.Group.Pi.Units

/-! Block-diagonal matrices split the Levi projection. This
construction commutes with change of coefficient ring. -/

noncomputable section

open NumberField IsDedekindDomain Matrix
open scoped Classical

namespace GlobalTheory.GLp

variable {n m : ℕ} {d : Fin m → ℕ}

def blockDiagonalGL {R : Type*} [CommRing R] (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n) :
    (∀ j : Fin m, GL (Fin (d j)) R) →* GL (Fin n) R :=
  (Units.map ((Matrix.reindexRingEquiv R e).toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun j => Fin (d j)) R)).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

theorem map_blockDiagonalGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n) (g : ∀ j, GL (Fin (d j)) R) :
    GeneralLinearGroup.map f (blockDiagonalGL e g) =
      blockDiagonalGL e (fun j => GeneralLinearGroup.map f (g j)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f (Matrix.blockDiagonal' (fun a => (g a).val) (e.symm i) (e.symm j)) =
    (Matrix.blockDiagonal' fun a => ((g a).val).map f) (e.symm i) (e.symm j)
  exact congrFun (congrFun (Matrix.blockDiagonal'_map (fun a => (g a).val) f f.map_zero) (e.symm i)) (e.symm j)

def blockDiagonalParabolicOver {k : Type} [Field k]
    (e : (Σ a : Fin m, Fin (d a)) ≃ Fin n) (g : ∀ j, GL (Fin (d j)) k) : blockParabolic k (parabolicLabel d e) :=
  ⟨blockDiagonalGL e g, fun {i j} hij => by
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
    change (e.symm (e ⟨b, j⟩)).1.val < (e.symm (e ⟨a, i⟩)).1.val at hij
    rw [e.symm_apply_apply, e.symm_apply_apply] at hij
    have hba : b ≠ a := fun h => (ne_of_lt hij) (congrArg Fin.val h)
    change Matrix.blockDiagonal' (fun c => (g c).val) (e.symm (e ⟨a, i⟩))
      (e.symm (e ⟨b, j⟩)) = 0
    rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hba.symm]⟩

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

local notation "L" => HeightOneSpectrum.adicCompletion F v

def blockDiagonalParabolic (g : ∀ j, GL (Fin (d j)) L) : blockParabolic L (parabolicLabel d e) :=
  blockDiagonalParabolicOver e g

@[simp] theorem coordinateLevi_blockDiagonalParabolic (g : ∀ j, GL (Fin (d j)) L) :
    coordinateLevi v d e (blockDiagonalParabolic v e g) = g := by
  funext a
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Matrix.blockDiagonal' (fun c => (g c).val) (e.symm (e ⟨a, i⟩))
    (e.symm (e ⟨a, j⟩)) = (g a).val i j
  rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.coordinateLevi_blockDiagonalParabolic
