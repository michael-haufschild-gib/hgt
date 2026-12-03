import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BruhatCellInducingRadical
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CoinvariantsSurjectiveRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionBlockHalfModulus
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IntegralParabolicModulus
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothRepresentationScalarTwist

/-! In the Bruhat fibre the inducing half modulus is one. Its
coefficient coinvariants are the Jacquet coinvariants for the
unipotent radical inside the inducing Levi. -/

noncomputable section

open Matrix Representation NumberField IsDedekindDomain

namespace GlobalTheory.GLp

variable {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {n p m : ℕ} {dβ : Fin p → ℕ} {dγ : Fin m → ℕ}
    (eβ : (Σ i : Fin p, Fin (dβ i)) ≃ Fin n) (eγ : (Σ j : Fin m, Fin (dγ j)) ≃ Fin n)
    (w : Equiv.Perm (Fin n))
    {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "L" => v.maximalIdeal.adicCompletion F
local notation "β" => parabolicLabel dβ eβ
local notation "γ" => parabolicLabel dγ eγ
local notation "P" => blockParabolic L β
local notation "Q" => blockParabolic L γ
local notation "N" => MonoidHom.ker (coordinateLeviOver (k := L) dγ eγ)
local notation "A" => cellIntersection P Q (blockPermMatrix L w)
local notation "U" => cellIntersection A N 1
local notation "c" => coordinateLeviOver (k := L) dβ eβ
local notation "g" => bruhatFibreToLeftParabolic (K := L) eβ eγ w
local notation "f" => bruhatFibreToInducingRadical (K := L) eβ eγ w

local notation "R" => bruhatInducingRadical (K := L) eβ eγ w

def bruhatNormalizedFibreRepresentation
    (σ : Representation ℂ (∀ j : Fin p, GL (Fin (dβ j)) L) V) : Representation ℂ U V :=
  (Representation.scalarTwist (σ.comp c)
    ((leviHalfModulus v.maximalIdeal dβ).comp c)).comp g

def bruhatInducingRadicalRepresentation
    (σ : Representation ℂ (∀ j : Fin p, GL (Fin (dβ j)) L) V) : Representation ℂ R V :=
  σ.comp (R).subtype

private theorem normalizedCellFibre_eq_inducingRadical
    (σ : Representation ℂ (∀ j : Fin p, GL (Fin (dβ j)) L) V) :
    bruhatNormalizedFibreRepresentation v eβ eγ w σ =
      (bruhatInducingRadicalRepresentation v eβ eγ w σ).comp f := by
  apply MonoidHom.ext
  intro u
  apply LinearMap.ext
  intro z
  let x := f u
  let q := blockDiagonalParabolicOver eβ x.val
  have hq : q.val ∈ blockUnipotentRadical L (γ ∘ ⇑(w⁻¹)) := x.property
  have hproj : c q = x.val := coordinateLeviOver_leftInverse eβ x.val
  have hM := blockParabolicModulus_of_radical eβ (γ ∘ ⇑(w⁻¹)) hq
  rw [hproj] at hM
  have hχ : (leviHalfModulus v.maximalIdeal dβ x.val : ℂ) = 1 := by
    rw [leviHalfModulus_eq_haarSqrt v dβ, hM]
    simp
  change (leviHalfModulus v.maximalIdeal dβ x.val : ℂ) • σ x.val z = σ x.val z
  rw [hχ, one_smul]

def bruhatInducingCoinvariantsEquiv
    (σ : Representation ℂ (∀ j : Fin p, GL (Fin (dβ j)) L) V) :
    Coinvariants (bruhatNormalizedFibreRepresentation v eβ eγ w σ) ≃ₗ[ℂ]
      Coinvariants (bruhatInducingRadicalRepresentation v eβ eγ w σ) := by
  rw [normalizedCellFibre_eq_inducingRadical v eβ eγ w σ]
  exact Coinvariants.equivOfSurjective (bruhatInducingRadicalRepresentation v eβ eγ w σ) f
    (bruhatFibreToInducingRadical_surjective eβ eγ w)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.bruhatNormalizedFibreRepresentation
#print axioms GlobalTheory.GLp.bruhatInducingRadicalRepresentation
#print axioms GlobalTheory.GLp.bruhatInducingCoinvariantsEquiv
