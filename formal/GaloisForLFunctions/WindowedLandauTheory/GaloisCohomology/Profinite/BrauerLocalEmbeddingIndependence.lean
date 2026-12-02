import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerSameBaseEmbedding
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyInnerConjugation

/-! Local Brauer restriction is independent of the embedding of the
normal top field, since inner conjugation acts trivially on cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

private theorem galRestrictAlong_aut (g : Gal(L/K)) :
    galRestrictAlong K K L L g.toAlgHom = innerConjHom g := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply g.injective
  have h := galRestrictAlong_commutes K K L L g.toAlgHom σ x
  change g (galRestrictAlong K K L L g.toAlgHom σ x) = σ (g x) at h
  exact h.trans (by
    change σ (g x) = g ((g⁻¹ * σ * g) x)
    simp only [mul_assoc, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply])

theorem brauerMapAlong_aut (g : Gal(L/K)) : brauerMapAlong K K L L g.toAlgHom = 𝟙 _ := by
  rw [← cohomologyInnerConj_eq_id 2 (galUnits.{0} K L) g]
  exact cohomologyMapAlong_congr _ _ _ _ (galRestrictAlong_aut g)
    (fun _ => Additive.toMul.injective (Units.ext rfl)) 2

variable {F Ω : Type} [Field F] [Field Ω] [Algebra K F] [Algebra K Ω] [Algebra F Ω]
  [IsScalarTower K F Ω] [IsGalois F Ω]

theorem brauerMapAlong_eq_of_embeddings (e₁ e₂ : L →ₐ[K] Ω) :
    brauerMapAlong K F L Ω e₁ = brauerMapAlong K F L Ω e₂ := by
  letI : Algebra L Ω := e₂.toRingHom.toAlgebra
  letI : IsScalarTower K L Ω := .of_algebraMap_eq fun x => (e₂.commutes x).symm
  let g : Gal(L/K) := e₁.restrictNormal' L
  have h : e₁ = e₂.comp g.toAlgHom := AlgHom.ext fun x =>
    (AlgHom.restrictNormal_commutes e₁ L x).symm
  rw [h]
  have hcomp := brauerMapAlong_comp (J := F) g.toAlgHom e₂
  change brauerMapAlong K F L Ω (e₂.comp g.toAlgHom) = _ at hcomp
  rw [hcomp, brauerMapAlong_aut, Category.id_comp]

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerMapAlong_eq_of_embeddings
