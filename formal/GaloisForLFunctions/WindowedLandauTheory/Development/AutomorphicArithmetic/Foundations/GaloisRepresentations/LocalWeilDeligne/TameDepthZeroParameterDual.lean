import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TameDepthZeroParameter
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneDualCompatibility
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionCentralCharacterDual
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionDepthZeroOfInflatedType
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.PadicGeneralLinearHomeomorphism
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.FiniteTypeDualInflation
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.EllipticNameDual

/-! Dualizing one inflated cuspidal type inverts its regular
elliptic name. The characteristic polynomial at inertia and the
determinant at Frobenius identify the associated dual parameter. -/

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Representation
open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.GLq
open GlobalTheory.Published GlobalTheory.PRep GlobalTheory.EllipticCharacters

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

theorem tame_cuspidal_parameter_smoothDual {α : Weil h →* Fvˣ} (hα : IsLocalArtin E Ω α)
    {p n : ℕ} [Fact p.Prime] (i : ℚ_[p] ≃+* Fv) (hi : Continuous i)
    (π π' : IrrRep (GL (Fin n) Fv)) (e : π'.ρ.Equiv π.ρ.smoothDual)
    (hc : IrrGL.IsCusp (⟨n, π.cl⟩ : IrrGL Fv)) (hc' : IrrGL.IsCusp (⟨n, π'.cl⟩ : IrrGL Fv))
    (hd : IrrGL.DepthZero v (⟨n, π.cl⟩ : IrrGL Fv))
    {a : WD h} (ha : IsTameCuspidalParameter α ⟨n, π.cl⟩ a) :
    IrrGL.DepthZero v (⟨n, π'.cl⟩ : IrrGL Fv) ∧ IsTameCuspidalParameter α ⟨n, π'.cl⟩ a.lpDual := by
  let f := GeneralLinearGroup.map (n := Fin n) i.toRingHom
  have hf : Continuous f := Units.continuous_map (continuous_id.matrix_map hi)
  have hfo : IsOpenMap f := isOpenMap_generalLinear_padicChart v i hi
  obtain ⟨τ, hτ, hπ⟩ := exists_inflated_cuspidal_type v i hi hc.1 π
    ((IrrGL.isCusp_mk_iff π).mp hc).2 ((IrrGL.depthZero_mk_iff v π).mp hd)
  obtain ⟨j, hj₀, hj⟩ := hasInflatedType_smoothDual_comp π.ρ τ f hf hfo π.smooth hτ hπ
  have hπ' : HasInflatedType (π'.ρ.comp f) (finiteTypeDual τ) := by
    refine ⟨e.symm.toLinearEquiv.toLinearMap.comp j, ?_, fun k w => ?_⟩
    · intro hz
      apply hj₀
      apply LinearMap.ext
      intro w
      apply e.symm.toLinearEquiv.injective
      exact (LinearMap.congr_fun hz w).trans (map_zero e.symm.toLinearEquiv).symm
    · change e.symm.toLinearEquiv (j ((finiteTypeDual τ).ρ (integralReduction p (Fin n) k) w)) =
        π'.ρ (f (integralInclusion p (Fin n) k)) (e.symm.toLinearEquiv (j w))
      rw [hj k w]
      exact IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap _ _
  have hd' := depthZero_of_inflated_type v i hi π' (finiteTypeDual τ) hπ'
  obtain ⟨b, hb⟩ := exists_tame_cuspidal_parameter i hi hα ⟨n, π'.cl⟩ hc' hd'
  refine ⟨hd', ?_⟩
  obtain ⟨D⟩ := exists_localTameStage h (n := n) i hi hc.1
  obtain ⟨θ, hθ, hname⟩ := exists_ellipticName_of_isCusp hc.1 D.residue_rank τ.character hτ
  have hτ' := isCusp_finiteTypeDual τ hτ
  have hname' : HasEllipticName θ⁻¹ (finiteTypeDual τ).character := by
    rw [funext (finiteTypeDual_character τ)]
    exact hname.inverse hc.1 D.residue_rank
  have hAI := (ha.types p i hi D D.inertiaResidue D.inertiaResidue_spec τ hτ θ hθ hname π rfl hπ).2
  have hBI := (hb.types p i hi D D.inertiaResidue D.inertiaResidue_spec (finiteTypeDual τ) hτ'
    θ⁻¹ (regular_inv hθ) hname' π' rfl hπ').2
  have hDI (t : Ine (F := E) A) : a.lpDual.charpoly (ineIncl h t) =
      ∏ j ∈ Finset.range n, (X - C (((θ⁻¹) (D.inertiaResidue t ^ p ^ j) : ℂˣ) : ℂ)) := by
    rw [WD.charpoly_dual, ← map_inv, hAI]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_inv, inv_pow, map_inv, MonoidHom.inv_apply]
  have hdet : b.detChar (frob h) = a.lpDual.detChar (frob h) := by
    rw [WD.detChar_dual, ha.determinant, hb.determinant, IrrGL.centralCharacter_smoothDual v π π' e]
    rfl
  have he : b = a.lpDual := by
    obtain ⟨m, u, hu⟩ := a.lpDual.exists_rep
    obtain ⟨l, s, hs⟩ := b.exists_rep
    have hp := (padicIso_place_normalization v i hi).2.2.1
    have hdu := ha.irreducible.dual
    rw [← hu, ← hs] at hdet ⊢
    apply WD.sound
    apply WDRep.iso_of_inertiaPolynomial_at_tameStage D hc.1 hp θ⁻¹ (regular_inv hθ) s u
    · exact (WD.irreducible_mk_iff s).mp (hs.symm ▸ hb.irreducible)
    · exact (WD.irreducible_mk_iff u).mp (hu.symm ▸ hdu)
    · intro t
      rw [← WD.charpoly_mk, hs]
      exact hBI t
    · intro t
      rw [← WD.charpoly_mk, hu]
      exact hDI t
    · have he := congrArg (fun z : ℂˣ => (z : ℂ)) hdet
      change ((WD.mk s).detChar (frob h) : ℂ) = ((WD.mk u).detChar (frob h) : ℂ) at he
      rw [WD.detChar_mk, WD.detChar_mk] at he
      exact he
  exact he ▸ hb

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.tame_cuspidal_parameter_smoothDual
