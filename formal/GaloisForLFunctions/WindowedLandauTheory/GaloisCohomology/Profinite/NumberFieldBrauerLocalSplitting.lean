import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerLocalizationBaseChange
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceCompletions
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CanonicalBrauerInvariantScaling
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionValuativeExtension
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionDecompositionGroup

/-! A restriction of a global Brauer class is trivial at a place if the
local extension degree kills its finite-place invariant, or if the
class was already trivial at the infinite place below. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GlobalTheory.Reciprocity
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver
open scoped GlobalTheory.Reciprocity GlobalTheory.CompanionTheory.LocalField

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K E : FiniteSubfield} [Fact (K ≤ E)]

local instance (B : FiniteSubfield) : IsGalois B.1 ℚ̄ :=
  IsGalois.tower_top_of_isGalois ℚ B.1 ℚ̄

local instance : IsScalarTower K.1 E.1 ℚ̄ := .of_algebraMap_eq fun _ => rfl

section Finite

variable (v : HeightOneSpectrum (𝓞 K.1)) (w : finitePlacesAbove E.1 v)

local instance (B : FiniteSubfield) (u : HeightOneSpectrum (𝓞 B.1)) :
    CharZero (u.adicCompletion B.1) :=
  charZero_of_injective_algebraMap (algebraMap B.1 (u.adicCompletion B.1)).injective

private abbrev lowerCompletion := v.adicCompletion K.1

private abbrev upperCompletion := w.val.adicCompletion E.1

local notation "Fᵥ" => lowerCompletion v
local notation "E𝓌" => upperCompletion v w

theorem finitePlace_brauerRes_eq_zero_of_finrank_smul (x : galoisBrauerGroup K.1 ℚ̄)
    (h : Module.finrank Fᵥ E𝓌 • brauerInvOfIsSepClosure Fᵥ (AlgebraicClosure Fᵥ)
      ((brauerMapAlong K.1 Fᵥ ℚ̄ (AlgebraicClosure Fᵥ)
        (idelePlaceLocalEmbedding (.inr v))).hom x) = 0) :
    (brauerMapAlong E.1 E𝓌 ℚ̄ (AlgebraicClosure E𝓌)
      (idelePlaceLocalEmbedding (.inr w.val))).hom ((brauerRes K.1 E.1 ℚ̄).hom x) = 0 := by
  letI : Algebra.IsAlgebraic Fᵥ E𝓌 := Algebra.IsAlgebraic.of_finite Fᵥ E𝓌
  letI : Module.IsTorsionFree Fᵥ E𝓌 := DivisionSemiring.to_moduleIsTorsionFree
  let c : E𝓌 →ₐ[Fᵥ] AlgebraicClosure Fᵥ := IsAlgClosed.lift
  let e : ℚ̄ →ₐ[K.1] AlgebraicClosure Fᵥ := idelePlaceLocalEmbedding (.inr v)
  refine brauerRes_local_eq_zero_of c e (idelePlaceLocalEmbedding (.inr w.val)) x ?_
  letI : Algebra E𝓌 (AlgebraicClosure Fᵥ) := c.toRingHom.toAlgebra
  let z := (brauerMapAlong K.1 Fᵥ ℚ̄ (AlgebraicClosure Fᵥ) e).hom x
  change ∀ [IsScalarTower Fᵥ E𝓌 (AlgebraicClosure Fᵥ)] [IsAlgClosure E𝓌 (AlgebraicClosure Fᵥ)],
    (brauerRes Fᵥ E𝓌 (AlgebraicClosure Fᵥ)).hom z = 0
  intro hTower hClosure
  apply (brauerInvOfIsSepClosure_bijective E𝓌 (AlgebraicClosure Fᵥ)).1
  rw [brauerInvOfIsSepClosure_brauerRes, map_zero]
  exact h

end Finite

section Infinite

variable (v : InfinitePlace K.1) (w : infinitePlacesAbove E.1 v)

local instance (B : FiniteSubfield) (u : InfinitePlace B.1) : CharZero u.Completion :=
  charZero_of_injective_algebraMap (algebraMap B.1 u.Completion).injective

theorem infinitePlace_brauerRes_eq_zero_of_eq_zero (x : galoisBrauerGroup K.1 ℚ̄)
    (hx : (brauerMapAlong K.1 v.Completion ℚ̄ (AlgebraicClosure v.Completion)
      (idelePlaceLocalEmbedding (.inl v))).hom x = 0) :
    (brauerMapAlong E.1 w.val.Completion ℚ̄ (AlgebraicClosure w.val.Completion)
      (idelePlaceLocalEmbedding (.inl w.val))).hom ((brauerRes K.1 E.1 ℚ̄).hom x) = 0 := by
  letI : IsScalarTower K.1 E.1 w.val.Completion := .of_algebraMap_eq fun _ => rfl
  let F := v.Completion
  let W := w.val.Completion
  let Ω := AlgebraicClosure F
  let e : ℚ̄ →ₐ[K.1] Ω := idelePlaceLocalEmbedding (.inl v)
  let c : W →ₐ[F] Ω := IsAlgClosed.lift
  refine brauerRes_local_eq_zero_of c e (idelePlaceLocalEmbedding (.inl w.val)) x ?_
  letI : Algebra W Ω := c.toRingHom.toAlgebra
  let z := (brauerMapAlong K.1 F ℚ̄ Ω e).hom x
  change ∀ [IsScalarTower F W Ω] [IsAlgClosure W Ω], (brauerRes F W Ω).hom z = 0
  intro hTower hClosure
  let r := (brauerRes F W Ω).hom
  exact (congrArg r (show z = 0 from hx)).trans (map_zero r)

end Infinite

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finitePlace_brauerRes_eq_zero_of_finrank_smul
#print axioms GroundTheory.ProfCoh.infinitePlace_brauerRes_eq_zero_of_eq_zero
