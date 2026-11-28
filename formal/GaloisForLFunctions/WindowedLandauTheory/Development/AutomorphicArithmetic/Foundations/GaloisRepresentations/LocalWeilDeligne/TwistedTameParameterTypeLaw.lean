import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TwistedTameCuspidalParameter
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneRankOneClassification
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionDepthZeroOfInflatedType

/-! An inflated type forces depth zero. On such a class the
twisted parameter agrees with the depth-zero parameter, and
the rank-one parameter is determined by its character. -/

noncomputable section

open NumberField IsDedekindDomain Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.PRep

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

variable {α : Weil h →* (v.adicCompletion E)ˣ} (hα : IsLocalArtin E Ω α)

theorem IsTameCuspidalParameter.twistedTame {x : IrrGL Fv} {a : WD h}
    (hx : x.IsCusp) (hd : x.DepthZero v) (ha : IsTameCuspidalParameter α x a) :
    IsTwistedTameCuspidalParameter hα x a := by
  have hs : IsOpen ((1 : Fvˣ →* ℂˣ).ker : Set Fvˣ) := by simp
  refine ⟨x, a, 1, hs, hx, hd, ha, (IrrGL.detTwist_one x hs).symm, ?_⟩
  have he : (1 : Fvˣ →* ℂˣ).comp α = 1 := MonoidHom.ext fun _ => rfl
  have hs' := IsLocalArtin.smooth E Ω hα hs
  exact ((WD.lpTwist_congr a he _ (he ▸ hs')).trans (WD.lpTwist_one a _)).symm

theorem IsTwistedTameCuspidalParameter.types {x : IrrGL Fv} {a : WD h}
    (hx : x.IsCusp) (ha : IsTwistedTameCuspidalParameter hα x a) : a.HasInflatedTypes x := by
  intro p _ i hi D r hr τ hτ θ hθ hname σ hσ ht
  have hd : x.DepthZero v := by
    have hc : (⟨x.1, σ.cl⟩ : IrrGL Fv) = x := (congrArg (Sigma.mk x.1) hσ).trans (by cases x; rfl)
    exact hc ▸ depthZero_of_inflated_type v i hi σ τ ht
  obtain ⟨b, hb⟩ := exists_tame_cuspidal_parameter i hi hα x hx hd
  have e := twisted_tame_cuspidal_parameter_unique hα i hi ha (hb.twistedTame hα hx hd)
  rw [e]
  exact hb.types p i hi D r hr τ hτ θ hθ hname σ hσ ht

theorem hasInflatedTypes_rank_one {x : IrrGL Fv} (hx : x.IsCusp) (h1 : x.1 = 1) :
    (WD.lpOfChar ((x.centralCharacter v).comp α) (IsLocalArtin.smooth E Ω hα (x.isOpen_ker_centralCharacter v))).HasInflatedTypes x := by
  intro p _ i hi D r hr τ hτ θ hθ hname σ hσ ht
  have hd : x.DepthZero v := by
    have hc : (⟨x.1, σ.cl⟩ : IrrGL Fv) = x := (congrArg (Sigma.mk x.1) hσ).trans (by cases x; rfl)
    exact hc ▸ depthZero_of_inflated_type v i hi σ τ ht
  obtain ⟨a, ha⟩ := exists_tame_cuspidal_parameter i hi hα x hx hd
  have he := a.eq_lpOfChar_of_lpDim_eq_one ha.irreducible (ha.rank.trans h1)
  have hca : WD.lpOfChar a.detChar a.smooth_detChar =
      WD.lpOfChar ((x.centralCharacter v).comp α) (IsLocalArtin.smooth E Ω hα (x.isOpen_ker_centralCharacter v)) := by
    have hc (χ ξ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (hξ : IsSmooth ξ) (e : χ = ξ) :
        WD.lpOfChar χ hχ = WD.lpOfChar ξ hξ := by
      subst ξ
      rfl
    exact hc _ _ _ _ ha.determinant
  rw [← hca, ← he]
  exact ha.types p i hi D r hr τ hτ θ hθ hname σ hσ ht

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.hasInflatedTypes_rank_one
