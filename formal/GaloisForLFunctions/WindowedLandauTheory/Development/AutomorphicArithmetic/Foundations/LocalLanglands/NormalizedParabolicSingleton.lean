import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.NormalizedParabolicInduction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ExternalTensorSingleton
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionSurjective

/-! With one block the parabolic is the full group and the half modulus
is trivial. Normalized induction recovers the given smooth representation. -/

noncomputable section

open Matrix NumberField IsDedekindDomain Representation
open GlobalTheory.Reciprocity
open scoped TensorProduct

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

local notation "L" => HeightOneSpectrum.adicCompletion F v

variable (e : (Σ _ : Fin 1, Fin n) ≃ Fin n)

private theorem coordinateLevi_fin_one
    (he : ∀ (i : Fin 1) (j : Fin n), e ⟨i, j⟩ = j)
    (p : blockParabolic L (parabolicLabel (fun _ : Fin 1 => n) e)) :
    coordinateLevi v (fun _ : Fin 1 => n) e p 0 = p.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change p.val.val (e ⟨0, i⟩) (e ⟨0, j⟩) = p.val.val i j
  simp only [he]

private theorem leviHalfModulus_fin_one (g : Fin 1 → GL (Fin n) L) :
    leviHalfModulus v (fun _ : Fin 1 => n) g = 1 := by
  have h (i : Fin 1) : halfModulusExponent (fun _ : Fin 1 => n) i = 0 := by
    have h₁ : (Finset.univ : Finset (Fin 1)).filter (i < ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j _
      rw [show j = i from Subsingleton.elim j i]
      exact lt_irrefl i
    have h₂ : (Finset.univ : Finset (Fin 1)).filter (· < i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j _
      rw [show j = i from Subsingleton.elim j i]
      exact lt_irrefl i
    simp only [halfModulusExponent, h₁, h₂, Finset.sum_empty, sub_self, zero_div]
  change (∏ i : Fin 1, completionAbsPow v (halfModulusExponent (fun _ : Fin 1 => n) i)
    (g i).det) = 1
  simp only [h, completionAbsPow_zero, MonoidHom.one_apply, Finset.prod_const_one]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def normalizedParabolicInductionFinOneEquiv (π : Representation ℂ (GL (Fin n) L) V)
    (hs : ∀ x : V, IsOpen {g : GL (Fin n) L | π g x = x})
    (he : ∀ (i : Fin 1) (j : Fin n), e ⟨i, j⟩ = j) :
    π.Equiv (normalizedParabolicInduction v (fun _ : Fin 1 => n) e (fun _ => π)) := by
  let P := blockParabolic L (parabolicLabel (fun _ : Fin 1 => n) e)
  have hsurj : Function.Surjective P.subtype := by
    intro g
    refine ⟨⟨g, ?_⟩, rfl⟩
    intro i j hij
    change (e.symm j).1.val < (e.symm i).1.val at hij
    rw [show (e.symm i).1 = (e.symm j).1 from Subsingleton.elim _ _] at hij
    exact (lt_irrefl _ hij).elim
  let E := externalTensorSingletonEquiv (fun _ : Fin 1 => π) 0
  let J : (normalizedParabolicAction v (fun _ : Fin 1 => n) e (fun _ => π)).Equiv
      (π.comp P.subtype) := Representation.Equiv.mk E.toLinearEquiv fun p =>
    LinearMap.ext fun x => by
      change E (normalizedParabolicAction v (fun _ : Fin 1 => n) e (fun _ => π) p x) =
        π p.val (E x)
      simp only [normalizedParabolicAction, scalarTwist_apply, MonoidHom.comp_apply,
        leviHalfModulus_fin_one v, Units.val_one, one_smul]
      let g := coordinateLevi v (fun _ : Fin 1 => n) e p
      have h := IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g x
      change E (externalTensor (fun _ : Fin 1 => π) g x) = π (g 0) (E x) at h
      exact h.trans (congrArg (fun a => π a (E x)) (coordinateLevi_fin_one v e he p))
  exact (smoothInductionCompEquivOfSurjective P.subtype hsurj π hs).trans
    (smoothInductionEquiv P.subtype J).symm

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.normalizedParabolicInductionFinOneEquiv
